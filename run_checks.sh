#!/usr/bin/env bash
# Repeats the numbers of the paper that need no external data.
#   bash run_checks.sh          main numbers (about one minute)
#   bash run_checks.sh full     also Figure 3, the program comparisons and all exact checks
# Needs g++ with C++17 and OpenMP, and python3 with numpy.
set -eu
cd "$(dirname "$0")"
root=$PWD
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
for f in cpp/*.cpp; do
  g++ -O3 -std=c++17 -fopenmp "$f" -o "$bin/$(basename "$f" .cpp)"
done

echo "== Equal weights: five-task example (must be PASS)"
"$bin/equal_weights"
echo "== Section S2: samples, Algorithm 3.2 correct, intersection correct (seeds 11 and 27)"
for seed in 11 27; do "$bin/fast_algorithm" 15 100000 $seed < data/two_chains.txt; done
echo "== Section S7: the same with 10 and 11 runs"
for runs in 10 11; do for seed in 11 27; do "$bin/fast_algorithm" $runs 100000 $seed < data/two_chains.txt; done; done
echo "== Section 5.2: 95% values of the intersection order (column q95)"
"$bin/real_orders" data/one_order.txt 1000 20000 104
echo "== Section 5.2: 25 and 26 runs"
"$bin/genome_curves" 10000 25 26 < data/genome_order.txt
echo "== Section 5.3: two chains between a first and a last task, 208 runs"
for c in 5_25 15_15 1_29; do echo "chains $c"; "$bin/genome_curves" 1000 208 < data/chains_$c.txt; done
echo "== Section 5.3: accidental series cuts"
"$bin/why_cut" 5 25 208 10000

if [ "${1:-}" = full ]; then
  echo "== Figure 3"
  "$bin/genome_curves" 2000 5 8 10 13 16 20 25 30 40 50 70 100 150 200 300 400 500 700 1000 < data/genome_order.txt
  echo "== Section S5: checking new runs"
  "$bin/false_alarms" 1000 20 30 40 100 300 < data/genome_order.txt
  echo "== Section S5: 506, 113 and 33 runs with more samples"
  "$bin/genome_thresholds" 100000 0 506
  "$bin/genome_thresholds" 200000 1 113
  "$bin/genome_thresholds" 200000 2 33
  echo "== Section S5: accidental series cuts, 200000 samples"
  "$bin/why_cut" 5 25 208 200000 777000013 1
  echo "== Proposition 4.3"
  "$bin/equivalence"
  echo "== fast_algorithm.cpp against the separate exact program"
  "$bin/compare_programs"
  cd "$root/python"
  for f in algorithm_example lemma_2_1 lemma_2_2 two_orders_exact equation_4 lemma_3_5 theorem_3_3 \
           proposition_3_6 proposition_3_6_laws section_4 section_4_second inductive_miner miner_1098; do
    echo "== python/$f.py"
    python3 "$f.py"
  done
fi
