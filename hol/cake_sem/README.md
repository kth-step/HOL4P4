This directory contains a version of the HOL4P4 executable semantics that has been made modular with respect to certain optimizations: identifier type, optimization of table matching, and optimization of I/O. Please set appropriate identifier type (32-bit, 64-bit word) for your compilation target at the top of `p4_cake_auxLib.sml`, as well as optimization flags (`matching_optimization` and `io_optimization`). Note that setting `matching_optimization` will likely decrease performance; for this reason, it is disabled by default.

`p4_exec_sem_cakeScript.sml` contains an optimized reformulation of the regular executable semantics (found in `p4_exec_semScript.sml`).

`p4_cake_transformScript.sml` contains HOL4 functions to transform the actx and astate of the regular semantics to those of the optimized version. The SML functions are found in `p4_cake_transformLib.sml`.

`metatheory` contains a WIP sketch of a proof of correctness for the optimized semantics.

`programs` contains some P4 programs for evaluation purposes (for convenience, already imported to HOL4P4).

The `Holmakefile`s expect CakeML in a `cakeml` directory next to the HOL4P4 directory. If it is elsewhere, set the environment variable `CAKEMLDIR` to its absolute path.

To validate the semantics, run `validate_cake_sem.sh` (or `make validate_cake_sem` in the root directory). It imports the petr4 test programs that have STF files in the `hol4p4exe_stf` mode of the import tool (see `../p4_from_json`), fetching them first with `p4_from_json.sh fetch-tests` if needed, and builds their test theories in `validation_tests`. It fails unless the import gives the expected numbers of OK, FAIL and EXCLUDED programs and all test theories build. The programs that use features HOL4P4.EXE lacks are excluded; `../p4_from_json/hol4p4exe_externs.sml` lists the externs it implements.

## Uninitialised values are zero

P4 leaves unspecified the values of uninitialised variables and `out` parameters. HOL4P4's semantics models this with the random oracle in the architectural context: it reads every unspecified bit from the oracle, so it allows every possible choice. HOL4P4.EXE deliberately makes one fixed choice instead: **all such values are zero**, meaning false booleans, all-zero bit vectors and invalid headers. This is the run of HOL4P4's semantics with the all-false oracle `K F`, which is one of the runs that the semantics allows. A P4 program whose output depends on uninitialised values may therefore behave differently on other targets, but not in a way that HOL4P4's semantics rules out.

In this directory the choice is made in these places:

- `init_out_v_cake` (in `p4_cake_exec_semScript.sml`) initialises `out` parameters with zeroes. This semantics has no oracle.
- `transform_program` (in `p4_cake_transformLib.sml`) drops the oracle of the actx it translates, and evaluates the initial state with the all-false oracle. For example, registers start out with zeroes.
- The V1Model architecture code uses `K F` where the functions it shares with HOL4P4 take an oracle (the register functions in `p4_cake_arch_v1modelScript.sml`).
- The example programs in `programs` write their actx with a free `random_oracle` and then substitute `K F` for it.

That this semantics computes the same results as HOL4P4's semantics with the oracle `K F` is not proved (see `metatheory`). The validation tests are the evidence so far.

## Random numbers are not implemented

The V1Model extern `random` and the algorithm `HashAlgorithm.random` of `hash` are not implemented: the validation excludes the programs that use `random`, and the execution of `hash` with `HashAlgorithm.random` fails. Unlike uninitialised values, their purpose is to be random. Fixing them to zero is a run that HOL4P4's semantics allows, but it would defeat that purpose, and real random numbers would need a source of randomness in the CakeML program, such as an FFI call.
