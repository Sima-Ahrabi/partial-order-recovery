# How the Sampling Rule Affects Exact Recovery of Partial Orders

Code, results and Lean proofs for the paper with this title.

A process runs many times, and each run records the same tasks in some valid order. How many runs are needed to
recover all required precedences? The answer depends on how the order of each run is chosen. This repository
contains the recovery algorithm of the paper (Algorithm 3.2), the simulations, exact checks on small orders, and
machine-checked proofs of the combinatorial steps.

## Quick start

Run `python3 python/algorithm_example.py` from the repository root with Python 3.10 or later.
This standard-library example prints the Figure 2 sample, the recovered groups and a comparison
with the intersection order.

To try the reference implementation on a small log, use Python from the repository root.

```python
from python.algorithm_example import recover

runs = [("a", "b", "c"), ("b", "a", "c")]
print(sorted(recover(runs)))
# [('a', 'c'), ('b', 'c')]
```

Supply at least two complete sequences of the same distinct, hashable task labels.
Every label must occur exactly once in each sequence. The output contains ordered pairs,
including implied dependencies. This example recovers two parallel tasks followed by a third.
The sampling guarantees assume independent runs of a fixed order under the stated rule.
The fast C++ implementation supports 1–41 tasks and 2–1,000,000 runs per sample.
The C++ programs are research drivers for the supplied input formats.

## Reproduce the results

Use Bash with GNU g++ (C++17, OpenMP and 128-bit integer support) and Python 3.10+.
Install NumPy for the full check and Matplotlib for plotting. In a virtual environment, run

```bash
python3 -m pip install -r requirements.txt
bash run_checks.sh
bash run_checks.sh full > reproduced.txt
diff -u results/run_checks_full.txt reproduced.txt
```

The default command runs the main simulations. The full command also prints the Figure 3
data, program comparisons and small-order checks. It took about seven minutes on two cores.
Inspect the output, since some programs report discrepancies as counts rather than exit codes.
The reference run used g++ 13.3 on Ubuntu 24.04. A different C++ standard library can change
seeded results. The order of printed sets may also differ.

Run the following separately.

- **Figure 3.** `python3 python/figure_genome.py --no-tex` creates `genome.pdf` from the saved CSV.
  Omit `--no-tex` to use the original typography with pdfLaTeX, PGF and Latin Modern.
- **Table 4.** `bash table_4.sh > table_4.txt` repeats all 200,000 samples for each number of runs.
  It takes about half an hour on two cores.
- **Check of the Inductive Miner.** Compile `cpp/inductive_miner_genome.cpp` and run, for example,
  `./inductive_miner_genome print 50 0 1037 | python3 python/check_inductive_miner.py`.
- **Proofs.** See [lean/README.md](lean/README.md) for the Lean version and scope of the proofs.
- **External inputs.** See [data/README.md](data/README.md) for the cloud simulator and additional workflows.

## Contents

| Folder | Content |
|---|---|
| `cpp/` | The fast version of Algorithm 3.2 and the simulations |
| `python/` | A short, readable version of Algorithm 3.2, exact checks, and the scripts for the two applications |
| `lean/` | Machine-checked proofs in Lean 4 (see `lean/README.md`) |
| `data/` | Input orders (see `data/README.md`) |
| `results/` | Reference outputs and result tables |

## Which program gives which result

| Result | Program | Stored output |
|---|---|---|
| Figure 1 | `python/server_example.py` * | `server_example.txt` |
| Section 1 and Section S4, agent runs and numbers | `python/agent_sequences.py` *, `python/introduction_numbers.py` * | `agent_sequences.txt`, `introduction_numbers.txt` |
| Lemmas 2.1 and 2.2, numbers of Section 2 | `python/lemma_2_1.py`, `python/lemma_2_2.py` | `run_checks_full.txt` |
| Figure 2 | `python/algorithm_example.py` | `run_checks_full.txt` |
| Equation (4) and Lemma 3.5, exact checks | `python/equation_4.py`, `python/lemma_3_5.py` | `run_checks_full.txt` |
| Theorem 3.3, exact and numerical checks | `python/theorem_3_3.py` | `run_checks_full.txt` |
| Proposition 3.6 and Theorem 3.7, exact checks | `python/proposition_3_6.py`, `python/proposition_3_6_laws.py` | `run_checks_full.txt` |
| Section 4, exact checks | `python/section_4.py`, `python/section_4_second.py` | `run_checks_full.txt` |
| Proposition 4.3, test on 811,267 samples | `cpp/equivalence.cpp` | `run_checks_full.txt` |
| Table 3 | `python/cloud_runs.py` * | `cloud_runs.txt`, `cloud_runs.csv` |
| Section 5.1, 26,600 further queries | `python/cloud_histories.py` * | `cloud_histories.txt` |
| Figure 3 | `cpp/genome_curves.cpp`, `cpp/inductive_miner_genome.cpp`, `python/figure_genome.py` | `genome_curves.csv`, `genome_inductive_miner.csv` |
| Table 4 and Section S5 | `table_4.sh` with `cpp/genome_curves.cpp`, `cpp/genome_thresholds.cpp`, `cpp/inductive_miner_genome.cpp` | `genome_table_4.txt` |
| Section 5.2, new runs that are rejected | `cpp/false_alarms.cpp` | `genome_false_alarms.csv` |
| Section 5.3, seven tasks | `python/cloud_structure.py` *, `python/cloud_failure.py` * | `cloud_structure.txt`, `cloud_failure.txt` |
| Section 5.3, two chains | `cpp/genome_curves.cpp`, `cpp/why_cut.cpp` | `run_checks_full.txt` |
| Section S1 | `python/two_orders_exact.py` | `run_checks_full.txt` |
| Section S2 | `cpp/fast_algorithm.cpp`, `cpp/compare_programs.cpp` | `run_checks_full.txt` |
| Section S6 | `python/export_orders.py` *, `cpp/real_orders.cpp` | `real_orders.csv` |
| Section S7, claims and two chains | `python/inductive_miner_claim.py`, `python/inductive_miner.py`, `python/miner_1098.py`, `cpp/fast_algorithm.cpp` | `run_checks_full.txt` |
| Section S7, genome workflow | `python/immediate_successors.py` | `run_checks_full.txt` |
| Section S7, comparison with pm4py | `cpp/inductive_miner_genome.cpp`, `python/check_inductive_miner.py` † | `check_inductive_miner.txt` |

Programs with * need external data that are not included. `data/README.md` says where to get them.
The program with † uses the library [pm4py](https://pypi.org/project/pm4py/) (license AGPL v3) if it is installed. This library is not part of the repository.

## Additional validation rows

The full check repeats the five sample sizes reported in Section S5. The saved
`results/genome_false_alarms.csv` also includes nine additional sizes.
To regenerate the whole table from the repository root, run

```bash
g++ -O3 -std=c++17 -fopenmp cpp/false_alarms.cpp -o ./false_alarms
./false_alarms 1000 5 10 15 20 30 40 50 70 100 150 200 300 500 700 < data/genome_order.txt > validation.csv
diff -u results/genome_false_alarms.csv validation.csv
```

## Exact weights

Algorithm 3.2 adds edges of equal weight together. With floating-point numbers, rounding can separate equal
weights. `cpp/fast_algorithm.cpp` therefore uses whole numbers of 128 bits. `cpp/compare_programs.cpp` compares it
with a separate exact program on 911,267 samples; the answers are the same.

## License

The code is available under the MIT License. For the workflow orders in `data/`, see `data/README.md`.
