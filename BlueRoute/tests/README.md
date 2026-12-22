# Tests

`make test` builds and runs the self-contained unit tests:

| Target | Checks |
|---|---|
| `test_legality` | the ASAP7 rule boundaries (R1–R4), terminal access, topology, overlay isolation, minimum-area extension |
| `test-cycle` | a three-net rotation that succeeds only as a joint move |
| `test-window` | the via bounding-box admission rule and pad unions at worker-window boundaries |
| `test-bridge` | a trapped M4 landing between two fixed conductor ends |
| `test-readers` | the native LEF/DEF readers and the `brx` command line on the small fixtures in `tests/io/` |

`test-readers` needs the ASAP7 technology LEF. Set `ASAP7_LEF_DIR=/path/to/asap7/lef`.

`make test-rules` is the rule-calibration suite, and it is not part of `make test`. It builds miniature DEFs for each rule (`tests/rules/*.py`) and runs OpenROAD's `drt::check_drc` on them, checking 110 rule outcomes on both the clean and the failing side of each boundary. It needs an OpenROAD install and the routebench `tools/probe.py` helper.
