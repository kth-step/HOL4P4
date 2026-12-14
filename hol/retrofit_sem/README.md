`programs` contains some P4 programs for evaluation purposes (for convenience, already imported to HOL4P4).

The `Holmakefile`s expect CakeML in a `cakeml` directory next to the HOL4P4 directory. If it is elsewhere, set the environment variable `CAKEMLDIR` to its absolute path.

Note that this semantics is already set up for validation in the `p4_from_json` directory.

## Uninitialised values are zero

P4 leaves unspecified the values of uninitialised variables and `out` parameters. HOL4P4's semantics models this with the random oracle in the architectural context: it reads every unspecified bit from the oracle, so it allows every possible choice. The software switch deliberately makes one fixed choice instead: **all such values are zero**, meaning false booleans, all-zero bit vectors and invalid headers. The same holds for any other value the semantics takes from the oracle, such as the results of the V1Model `random` extern. A P4 program whose output depends on these values may therefore behave differently on other targets, but not in a way that HOL4P4's semantics rules out.

This directory translates HOL4P4's executable semantics itself, so the choice is made in one place: `arch_multi_exec_total_zero` (in `p4_exec_semProgScript.sml`), the function that the CakeML wrapper runs, fixes the oracle to the all-false oracle `K F`. Every run of the switch is therefore the run of HOL4P4's executable semantics with that oracle; the CakeML translator proves that the CakeML code computes this function. The example programs in `programs` also substitute `K F` for the oracle in their actx.
