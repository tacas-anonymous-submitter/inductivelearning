#!/bin/bash


# Timeout is 10min
TO=600
# RAM is in 1024-byte so we request for 200MB
VRAM=200000000
TMPDIR=/tmp/

OUT=logs/$(hostname).csv
PRETEND=0

while getopts p: opt; do
    case $opt in
        p) echo "we'll pretend"; PRETEND=1 ;;
        *) echo 'error in command line parsing' >&2
           exit 1
    esac
done


run_bench() {
    fname="$1"
    sname="$(basename "$fname")"
    t="$2"
    opt="$3"
    tmpfile="/tmp/bench-$sname-$(date -Iseconds)"

    echo "Running $sname with $opt"
    
    
    if [ $PRETEND -eq 1 ]; then
        echo "Pretend to ./run.py $1 -t $2 $3"
        return
    fi
    if (ulimit -v $VRAM && timeout $TO ./run.py $1 -t $2 $3) > $tmpfile; then
        outcome="$(tail "$tmpfile")"
        echo "   ok"
    else
        outcome="fail"
        echo "   fail"
    fi
    echo "$sname,$opt,$outcome,$(date +%s)," >> $OUT
}


run_oliveira() {
    (find "../models/MWSKF23/benchmarks/oliveira/04_11" -name "*.beta";
    find "../models/MWSKF23/benchmarks/oliveira/s12" -name "*.beta";
    find "../models/MWSKF23/benchmarks/oliveira/s13" -name "*.beta";
    ) | \
    while read fname; do
        run_bench "$fname" sep ""
    done
}

run_rmc() {
    for opt in "-r" "--no-rs" "--strict" "--no-strict"; do
        for i in {1..6}; do
            run_bench evenprot$i python "$opt"
        done
        find ../models/transducers/ -name "*.txt" | while read fname; do
            run_bench "$fname" tr "$opt"
        done
    done
}

run_oliveira
run_rmc
