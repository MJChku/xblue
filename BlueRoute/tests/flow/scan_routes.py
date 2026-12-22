# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Measure signal wire centerline length and via count in a brx routed DEF."""
import re
import sys

def scan(lines):
    units = length = vias = paths = nets = 0
    in_nets = False
    for line in lines:
        if not in_nets:
            if line.startswith(b"UNITS DISTANCE MICRONS "):
                units = int(line.split()[3])
            elif line.startswith(b"NETS "):
                nets = int(line.split()[1])
                in_nets = True
            continue
        if line.startswith(b"END NETS"):
            break
        if not line.startswith((b"  + ROUTED ", b"    NEW ")):
            continue
        paths += 1
        points = re.findall(rb"\( (-?\d+) (-?\d+) \)", line)
        if len(points) == 1 and line.split(b")", 1)[1].strip(b" ;\r\n"):
            vias += 1
        elif len(points) >= 2:
            x, y = map(int, points[0])
            for pt in points[1:]:
                xx, yy = map(int, pt)
                if xx != x and yy != y:
                    raise ValueError("non-Manhattan wire")
                length += abs(xx-x) + abs(yy-y)
                x, y = xx, yy
        else:
            raise ValueError(line)
    else:
        raise ValueError("missing END NETS")
    if not (units and paths):
        raise ValueError("missing units or routed paths")
    print(f"nets={nets} wl_dbu={length} units={units} wl_um={length / units:.3f} vias={vias}")

if __name__ == "__main__":
    if len(sys.argv) > 1:
        with open(sys.argv[1], "rb") as f:
            scan(f)
    else:
        scan(sys.stdin.buffer)
