#!/bin/bash
# Sequential (one process at a time, single-threaded) full benchmark. Same seeds 1..10 for all codes.
cd "$(dirname "$0")"
BIN=./target.nosync/release/h3bench
mkdir -p logs
for d in 50000 160000 1280000 5120000 10240000; do
  codes="base basepow coupled coupledpow"
  [ $d -le 1280000 ] && codes="$codes coupledseg"
  for c in $codes; do
    echo "# start $(date +%T) load: $(sysctl -n vm.loadavg)" > logs/${c}_${d}.load
    /usr/bin/time -l $BIN $c $d 10 1 > logs/${c}_${d}.log 2> logs/${c}_${d}.time
    echo "# end $(date +%T) load: $(sysctl -n vm.loadavg)" >> logs/${c}_${d}.load
  done
done
echo ALLDONE > logs/ALLDONE
