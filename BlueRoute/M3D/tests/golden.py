#!/usr/bin/env python3
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Replay pin-only inputs. Keep only digests in the source tree."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

PROJECT = Path(__file__).resolve().parents[1]
INTRO = dict(THREADS="4", K="2", WORKPCT="15", OMP_WAIT_POLICY="PASSIVE",
             OMP_DYNAMIC="FALSE", OMP_PROC_BIND="true")


def rows():
    with (PROJECT / "tests/golden.tsv").open() as source:
        return list(csv.DictReader(source, delimiter="\t"))


def environment(row, places):
    # Isolate a replay from a caller's loaded router profile.
    options = (PROJECT / "include/routing/config/options.def").read_text()
    names = set(re.findall(r"^\w+\((\w+),", options, re.M))
    env = {k: v for k, v in os.environ.items()
           if k not in names and not k.startswith(("OMP_", "GOMP_"))}
    if row["suite"] == "benchmarks":
        env.update(INTRO)
    else:
        profile = PROJECT / "profiles" / f'congested-{row["case"]}.cfg'
        env.update(token.split("=", 1) for token in profile.read_text().split())
    env["SEED"] = row["seed"]
    if places:
        env["OMP_PLACES"] = places
    return env


def official(repo, case, layout, suite, detail):
    run = subprocess.run([sys.executable, "-m", "m3d.cli", "evaluate", "--case", case,
                          "--sol", layout, "--suite", suite, "--out", detail],
                         cwd=repo, capture_output=True, text=True,
                         env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    if run.returncode:
        raise ValueError(run.stdout + run.stderr)
    result = json.loads(detail.read_text())
    if not result["legal"]:
        raise ValueError(f"official checker rejected {layout}")
    return result


def check_delays(scorer, case, layout, result):
    output = subprocess.check_output([scorer, case, layout], text=True)
    got = [tuple(map(int, line.split())) for line in output.splitlines()]
    expected = [(n["net"], n["delay"]) for n in result["nets"]]
    if sorted(got) != sorted(expected) or sum(delay for _, delay in got) != result["total_delay"]:
        raise ValueError(f"physical delay mismatch for {layout}")


def check_shared_trunk(repo, scorer, directory):
    # Both paths pay the first bottom-layer edge. The second sink also pays
    # the via and one top-layer edge. Vary each price independently.
    root, junction, bottom = (0, 0, 0), (1, 0, 0), (2, 0, 0)
    top, exit_pin = (1, 0, 1), (1, 1, 1)
    pins = [dict(id=i, cell=i, die=z, x=x, y=y, z=z)
            for i, (x, y, z) in enumerate((root, bottom, exit_pin))]
    instance = dict(format="m3d-instance", version=1, name="shared-trunk",
                    grid=dict(width=3, height=2, layers=2), pins=pins,
                    cells=[dict(id=p["id"], die=p["die"], x=p["x"], y=p["y"], w=1, h=1)
                           for p in pins], nets=[dict(id=0, driver=0, sinks=[1, 2])])
    edges = [(top, exit_pin), (junction, bottom), (top, junction), (root, junction)]
    layout = directory / "tree.json"
    layout.write_text(json.dumps(dict(format="m3d-submission", version=1, instance="shared-trunk",
                                      routes=[dict(net=0, edges=edges)])))
    case = directory / "unit.json"
    for low, high, via in ((4, 9, 7), (11, 2, 13)):
        instance["delay"] = dict(layer_delay=[low, high], via_delay=via)
        case.write_text(json.dumps(instance))
        result = official(repo, case, layout, "benchmarks", directory / "unit-check.json")
        if result["total_delay"] != 3*low + via + high:
            raise ValueError("shared trunk cost differs from the hand-computed delay")
        check_delays(scorer, case, layout, result)


def check_layout(args, row, directory, layout, case):
    digest = hashlib.sha256(layout.read_bytes()).hexdigest()
    result = official(args.repo, case, layout, row["suite"], directory / "check.json")
    if (digest, result["total_delay"]) != (row["sha256"], int(row["total"])):
        raise ValueError(f'{row}: got {digest}, official total {result["total_delay"]}')
    if args.mode in ("delays", "golden"):
        check_delays(args.scorer, case, layout, result)
    return digest


def run_router(argv, env, log):
    start = time.monotonic()
    with log.open("w") as diagnostics:
        result = subprocess.run(argv, env=env, stderr=diagnostics)
    wall = time.monotonic() - start
    if result.returncode:
        raise RuntimeError(f"router exited {result.returncode}\n" + log.read_text()[-3000:])
    return wall


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("smoke", "golden", "delays", "replay"))
    cli.add_argument("--repo", type=Path, default=os.environ.get("M3D_REPO"))
    cli.add_argument("--router", type=Path, default=PROJECT / "build/router")
    cli.add_argument("--scorer", type=Path, default=PROJECT / "build/score_layout")
    cli.add_argument("--replay", type=Path, default=PROJECT / "build/replay")
    cli.add_argument("--places", help="optional OpenMP CPU placement for this host")
    cli.add_argument("--case", choices=("01", "04", "10", "20"))
    cli.add_argument("--seed", help="restrict the golden matrix to this decimal seed")
    cli.add_argument("--suite", choices=("benchmarks", "benchmarks_congested"))
    cli.add_argument("--saved", nargs=2, metavar=("CASE", "SOLUTION"),
                     help="compare physical delays on an existing saved router layout")
    args = cli.parse_args()
    if not args.repo or not (args.repo / "m3d/cli.py").exists():
        cli.error("set M3D_REPO or pass --repo pointing to the M3D checkout")
    args.repo = args.repo.resolve()
    with tempfile.TemporaryDirectory(prefix="routing-test-") as scratch:
        directory = Path(scratch)
        if args.mode == "delays":
            check_shared_trunk(args.repo, args.scorer, directory)
        if args.saved:
            if args.mode != "delays":
                cli.error("--saved requires delays mode")
            case, layout = [Path(p).resolve() for p in args.saved]
            result = official(args.repo, case, layout, args.suite or case.parent.name,
                              directory / "check.json")
            check_delays(args.scorer, case, layout, result)
            print(f'{layout.name}: {len(result["nets"])} net delays, total {result["total_delay"]}')
            return
        panel = rows()
        intro = [r for r in panel if r["suite"] == "benchmarks"]
        if args.mode == "smoke":
            panel = [next(r for r in intro if r["case"] == "01")]
        elif args.mode in ("delays", "replay"):
            panel = intro
        panel = [r for r in panel if all(value is None or r[key] == value for key, value in
                 (("suite", args.suite), ("case", args.case), ("seed", args.seed)))]
        if not panel:
            cli.error("no matching golden rows")
        if args.mode == "replay":
            panel = panel + [panel[0]]
        inputs = [args.repo / r["suite"] / f'case_{r["case"]}.json' for r in panel]
        layouts = [directory / f"layout-{i}.json" for i in range(len(panel))]
        if args.mode == "replay":
            argv = [args.replay] + [p for pair in zip(inputs, layouts) for p in pair]
            run_router(argv, environment(panel[0], args.places), directory / "router.log")
        for r, case, layout in zip(panel, inputs, layouts):
            wall = None
            if args.mode != "replay":
                wall = run_router([args.router, case, layout], environment(r, args.places),
                                  directory / "router.log")
            digest = check_layout(args, r, directory, layout, case)
            elapsed = "" if wall is None else f"  {wall:.3f}s"
            print(f'{r["suite"]}/case_{r["case"]} seed {r["seed"]}  {digest}  {r["total"]}{elapsed}',
                  flush=True)


if __name__ == "__main__":
    main()
