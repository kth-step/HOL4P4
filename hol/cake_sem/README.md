This directory contains a version of the HOL4P4 executable semantics that has been made modular with respect to certain optimizations: identifier type, optimization of table matching, and optimization of I/O. Please set appropriate identifier type (32-bit, 64-bit word) for your compilation target at the top of `p4_cake_auxLib.sml`, as well as optimization flags (`matching_optimization` and `io_optimization`). Note that setting `matching_optimization` will likely decrease performance; for this reason, it is disabled by default.

`p4_exec_sem_cakeScript.sml` contains an optimized reformulation of the regular executable semantics (found in `p4_exec_semScript.sml`).

`p4_cake_transformScript.sml` contains HOL4 functions to transform the actx and astate of the regular semantics to those of the optimized version. The SML functions are found in `p4_cake_transformLib.sml`.

`metatheory` contains a WIP sketch of a proof of correctness for the optimized semantics.

`programs` contains some P4 programs for evaluation purposes (for convenience, already imported to HOL4P4).

The `Holmakefile`s expect CakeML in a `cakeml` directory next to the HOL4P4 directory. If it is elsewhere, set the environment variable `CAKEMLDIR` to its absolute path.

To validate the semantics, run `validate_cake_sem.sh` (or `make validate_cake_sem` in the root directory). It imports the petr4 test programs that have STF files in the `hol4p4exe_stf` mode of the import tool (see `../p4_from_json`), fetching them first with `p4_from_json.sh fetch-tests` if needed, and builds their test theories in `validation_tests`. It fails unless the import gives the expected numbers of OK, FAIL and EXCLUDED programs and all test theories build. The programs that use features HOL4P4.EXE lacks are excluded; `../p4_from_json/hol4p4exe_externs.sml` lists the externs it implements.
