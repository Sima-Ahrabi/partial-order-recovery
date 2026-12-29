#!/usr/bin/env bash
# Repeats the numbers of the paper that need no external data.
#   bash run_checks.sh          main numbers (a few minutes)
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
echo "== Section S6: the genome workflow with 1000 repetitions (column q95)"
"$bin/real_orders" data/one_order.txt 1000 20000 104
echo "== Table 4 with 20000 samples: 26, 20 and 14 runs of Algorithm 3.2"
"$bin/genome_curves" 20000 14 20 26 < data/genome_order.txt
echo "== Table 4 with 20000 samples: intersection"
"$bin/genome_thresholds" 20000 0 503
"$bin/genome_thresholds" 20000 1 113
"$bin/genome_thresholds" 20000 2 33
echo "== Table 4 with 20000 samples: Inductive Miner"
"$bin/inductive_miner_genome" 20000 0 1037
"$bin/inductive_miner_genome" 20000 1 366
"$bin/inductive_miner_genome" 20000 2 1492
echo "== Section 5.3: two chains between a first and a last task, 208 runs"
for c in 5_25 15_15 1_29; do echo "chains $c"; "$bin/genome_curves" 1000 208 < data/chains_$c.txt; done
echo "== Section 5.3: accidental series cuts"
"$bin/why_cut" 5 25 208 10000

if [ "${1:-}" = full ]; then
  echo "== Figure 3"
  "$bin/genome_curves" 2000 5 8 10 13 16 20 25 30 40 50 70 100 150 200 300 400 500 700 1000 1500 < data/genome_order.txt
  "$bin/inductive_miner_genome" csv 2000 0 5 100 200 300 500 600 700 800 900 1000 1100 1200 1500
  echo "== Section S5: checking new runs"
  "$bin/false_alarms" 1000 20 30 40 100 300 < data/genome_order.txt
  echo "== Section S5: accidental series cuts, 200000 samples"
  "$bin/why_cut" 5 25 208 200000 777000013 1
  echo "== Proposition 4.3"
  "$bin/equivalence"
  echo "== fast_algorithm.cpp against the separate exact program"
  "$bin/compare_programs"
  cd "$root/python"
  for f in algorithm_example lemma_2_1 lemma_2_2 two_orders_exact equation_4 lemma_3_5 theorem_3_3 \
           proposition_3_6 proposition_3_6_laws section_4 section_4_second inductive_miner miner_1098 inductive_miner_claim immediate_successors; do
    echo "== python/$f.py"
    python3 "$f.py"
  done
fi
