#!/bin/bash
#Note that this script relies on petr4.
#Usage: validate_cake_sem.sh [NTHREADS]

if [ $# -eq 0 ]; then
    NTHREADS=1
else
    NTHREADS=$1
fi

#Path to where this file is located
FILE=$(readlink -f "$0")
FILEPATH=$(dirname "$FILE")
cd ${FILEPATH}

P4_FROM_JSON=../p4_from_json/p4_from_json.sh

${P4_FROM_JSON} export validation_tests/ p4include/

${P4_FROM_JSON} convert-dir validation_tests/ -j ${NTHREADS} --mode hol4p4exe_stf --log validation_tests/import.log

cd validation_tests

Holmake

cd ..
