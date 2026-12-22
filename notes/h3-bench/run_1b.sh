#!/bin/bash
# Stück 1b: coupled_contig(_thin) vs basepow (+ basepaper at 1.28M only), seeds 1..10, PAIRED/interleaved design:
# for each d and seed, the four codes run back to back as separate single-threaded processes, so that slow
# load drifts hit all codes alike. Load is logged per process. Wait for load1 < 2: max 10 min before each d,
# max 60 s before each seed block (deviation from "10 min before each run": the machine stayed at load 4-15
# because of mds_stores/UnrealEditor, a 10-min wait per run would have cost ~20 h without effect).
cd "$(dirname "$0")"
BIN=./target.nosync/release/h3bench
mkdir -p logs1b
waitload() { # max seconds
  local n=$(( $1 / 10 ))
  for i in $(seq 1 $n); do
    l=$(sysctl -n vm.loadavg | awk '{print $2}')
    awk -v l="$l" 'BEGIN{exit !(l<2.0)}' && break
    sleep 10
  done
}
run() { # name args...   (skips runs that already completed, so the script can be resumed)
  local name=$1; shift
  grep -q "^# total" logs1b/${name}.log 2>/dev/null && return
  echo "# start $(date +%T) load: $(sysctl -n vm.loadavg)" > logs1b/${name}.load
  /usr/bin/time -l $BIN "$@" > logs1b/${name}.log 2> logs1b/${name}.time
  echo "# end $(date +%T) load: $(sysctl -n vm.loadavg)" >> logs1b/${name}.load
}
for d in 1280000 5120000 10240000; do
  [ -f logs1b/p_basepow_${d}_s10.log ] || waitload 600
  for s in 1 2 3 4 5 6 7 8 9 10; do
    waitload 60
    codes="basepow coupled_contig coupled_contig_thin"
    [ $d -le 1280000 ] && codes="$codes basepaper"   # basepaper (informational) only at 1.28M, to save time
    for c in $codes; do
      run p_${c}_${d}_s${s} $c $d 1 $s
    done
  done
done
for c in basepow coupled_contig; do
  run twoparty_${c}_1280000 twoparty $c 1280000 3 1
done
echo ALLDONE > logs1b/ALLDONE
