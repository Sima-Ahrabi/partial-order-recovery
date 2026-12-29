#!/usr/bin/env bash
# Table 4 of the paper and the success rates in Section S5: 200000 samples for each number of runs.
#   bash table_4.sh > table_4.txt          (about half an hour on two cores; compare with results/genome_table_4.txt)
set -eu
cd "$(dirname "$0")"
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
for f in genome_curves genome_thresholds inductive_miner_genome; do
  g++ -O3 -std=c++17 -fopenmp "cpp/$f.cpp" -o "$bin/$f"
done
echo "Table 4: genome workflow, 200000 samples for each number of runs"
echo "== Algorithm 3.2 (column algorithm_correct)"
"$bin/genome_curves" 200000 13 14 19 20 25 26 < data/genome_order.txt
echo "== Intersection (rule 0 uniform, 1 step-by-step, 2 random priorities)"
"$bin/genome_thresholds" 200000 0 501 502 503 504
"$bin/genome_thresholds" 200000 1 112 113
"$bin/genome_thresholds" 200000 2 32 33
echo "== Inductive Miner of 2013 (the same rules)"
"$bin/inductive_miner_genome" 200000 0 1034 1035 1036 1037 1038 1039
"$bin/inductive_miner_genome" 200000 1 364 365 366 367
"$bin/inductive_miner_genome" 200000 2 1489 1490 1491 1492
