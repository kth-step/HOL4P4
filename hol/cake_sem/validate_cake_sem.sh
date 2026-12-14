#!/bin/bash
# Validates HOL4P4.EXE, the CakeML-translated semantics, against test programs
# that come with STF files: imports them in the hol4p4exe_stf mode of the import
# tool and builds their test theories, which prove that the CakeML-translated
# semantics gives the outputs the STF files expect.
#
# Usage: validate_cake_sem.sh [-j N] [PETR4_CLONE]
#
# The tests are the petr4 tests that 'p4_from_json.sh fetch-tests' puts in
# ../p4_from_json/validation_tests (fetched first if that directory has none,
# from PETR4_CLONE if given), and the tests of HOL4P4.EXE in hol4p4exe_tests.
# Fails unless the import gives $EXPECTED and all the test theories build.
# Needs petr4 on PATH, and hol/p4_from_json built.
set -euo pipefail

EXPECTED="55 OK, 0 FAIL, 41 EXCLUDED"   # the import results

JOBS=1
if [ "${1:-}" = "-j" ]; then
    JOBS="${2:?-j needs a number}"
    shift 2
fi
PETR4_CLONE="${1:-}"

SCRIPT_DIR="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
P4_FROM_JSON="$SCRIPT_DIR/../p4_from_json/p4_from_json.sh"
SOURCE_TESTS="$SCRIPT_DIR/../p4_from_json/validation_tests"
TESTS="$SCRIPT_DIR/validation_tests"
LOG="$TESTS/import.log"

die() { echo "validate_cake_sem.sh: $*" >&2; exit 1; }

if ! ls "$SOURCE_TESTS"/*.p4 >/dev/null 2>&1; then
    "$P4_FROM_JSON" fetch-tests ${PETR4_CLONE:+"$PETR4_CLONE"}
fi
cp -f "$SOURCE_TESTS"/*.p4 "$SOURCE_TESTS"/*.stf "$TESTS/"
# The tests of HOL4P4.EXE that are not among the petr4 tests
cp -f "$SCRIPT_DIR"/hol4p4exe_tests/*.p4 "$SCRIPT_DIR"/hol4p4exe_tests/*.stf "$TESTS/"

"$P4_FROM_JSON" export "$TESTS"
"$P4_FROM_JSON" convert-dir "$TESTS" -j "$JOBS" --mode hol4p4exe_stf --log "$LOG"
counts="$(grep -c '^OK' "$LOG" || true) OK, $(grep -c '^FAIL' "$LOG" || true) FAIL, $(grep -c '^EXCLUDED' "$LOG" || true) EXCLUDED"

(cd "$TESTS" && Holmake -k -j "$JOBS") || die "some test theories failed to build (see the Holmake output above)"
[ "$counts" = "$EXPECTED" ] || die "expected the import to give $EXPECTED, but got $counts (see $LOG)"
echo "Validation of HOL4P4.EXE passed: $counts, and all test theories built."
