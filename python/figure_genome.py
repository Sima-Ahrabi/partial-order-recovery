"""Draws Figure 3 from results/genome_curves.csv and results/genome_inductive_miner.csv and writes genome.pdf.

Usage: python3 figure_genome.py [--no-tex]  (Matplotlib, with optional pdfLaTeX)
"""

import argparse
import csv
from pathlib import Path

import matplotlib

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--no-tex", action="store_true", help="Render with Matplotlib alone.")
args = parser.parse_args()
matplotlib.use("Agg" if args.no_tex else "pgf")
import matplotlib.pyplot as plt

plt.rcParams.update(
    {
        "pgf.texsystem": "pdflatex",
        "pgf.rcfonts": False,
        "text.usetex": not args.no_tex,
        "pgf.preamble": r"\usepackage[T1]{fontenc}\usepackage{lmodern}",
        "font.family": "serif",
        "font.size": 9,
    }
)
results = Path(__file__).parent.parent / "results"
R = list(csv.DictReader(open(results / "genome_curves.csv")))
M = list(csv.DictReader(open(results / "genome_inductive_miner.csv")))
get = lambda rule, col, T=R: [(int(r["N"]), 100 * int(r[col]) / int(r["runs"])) for r in T if r["rule"] == rule]
S = [
    ("Algorithm 3.2, uniform", get("uniform", "algorithm_correct"), "#257de0", "-", "o"),
    ("Intersection, random priorities", get("priority", "intersection_correct"), "#f47230", "--", "s"),
    ("Intersection, step-by-step", get("step", "intersection_correct"), "#00a07f", "-.", "^"),
    ("Intersection, uniform", get("uniform", "intersection_correct"), "#6a4ce2", ":", "D"),
    ("Inductive Miner, uniform", get("uniform", "miner_correct", M), "#c2185b", (0, (6, 1.3, 1, 1.3, 1, 1.3)), "v"),
]
plt.rcParams.update({"axes.linewidth": 1.05, "xtick.major.width": 1.05, "ytick.major.width": 1.05})
f, a = plt.subplots(figsize=(6, 2.45))
a.axhline(95, color="#9a9a9a", lw=1.1)
a.text(1640, 95, "95%" if args.no_tex else r"95\%", va="center", ha="left", fontsize=8, color="#444444")
for n, p, c, l, m in S:
    a.plot(
        *zip(*p), color=c, ls=l, marker=m, ms=4, lw=1.7, label=n, markeredgecolor="white", markeredgewidth=1.0
    )
a.set_xscale("log")
a.set_xticks([5, 10, 20, 50, 100, 200, 500, 1000])
a.set_xticklabels(["5", "10", "20", "50", "100", "200", "500", "1000"])
a.minorticks_off()
a.set_xlim(4.7, 1590)
a.set_ylim(-3, 104)
a.set_xlabel("Number of runs $N$")
a.set_ylabel("Exact recovery (%)" if args.no_tex else r"Exact recovery (\%)")
a.grid(axis="y", color="#e6e6e6", lw=1.05)
a.set_axisbelow(True)
for s in ("top", "right"):
    a.spines[s].set_visible(False)
a.legend(
    loc="upper center",
    bbox_to_anchor=(0.5, 1.36),
    ncol=2,
    frameon=False,
    fontsize=8,
    handlelength=3.2,
    columnspacing=2,
)
f.savefig("genome.pdf", bbox_inches="tight", pad_inches=0.02)
