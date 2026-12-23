#!/bin/zsh
# coupled DE thresholds, one process per d in parallel; N = 4 * L_max (power of two, >= 1024)
PY=/opt/homebrew/anaconda3/bin/python
cd ${0:a:h}
for d in 1.28e6 5.12e6 1.024e7 1e8 1e9 1e10; do
  N=$($PY -c "import math;L=2*(2*$d)**(1/3);print(max(1024,1<<math.ceil(math.log2(4*L))))")
  ( $PY coupled_de.py $d $N 1.0124 1.040 5e-4 > series_$d.log 2>&1 ) &
done
wait
echo SERIES_DONE
