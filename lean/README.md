# Machine-checked proofs

Lean 4, version 4.33.0. No other library is needed. Each file is independent:

```
cd lean
for file in *.lean; do lean "$file" || exit 1; done
```

Lean prints the axioms used by each theorem. They are at most `propext`, `Classical.choice` and `Quot.sound`, the
standard axioms of Lean. There is no `sorry` in the files.

| Statement of the paper | What is checked | Theorem |
|---|---|---|
| Lemma 2.1 | complete, for the three rules | `Rules.uniform_mono`, `Rules.step_mono`, `Rules.priority_mono` |
| Lemma 2.2 and the bound before equation (2) | the inequalities for the error probabilities | `Rules.two_orders`, `Rules.two_orders_uniform` |
| Lemma 3.4 | complete | `Recovery.correct_result` |
| Lemma 3.5 | all steps, given standard facts about independent uniform times | file `Covers.lean` |
| Appendix A.2 | the inequality for pairs of runs, the exchange of the first and last letter, and small estimates | file `Events.lean` |
| Proposition 3.6 | when a free task follows the chain, for random priorities | `Rules.free_task` |
| Theorem 3.7 | upper bound: x precedes y in at least the fraction 1/C_n of the valid sequences | `Rules.front_count` |
| Theorem 4.1 | upper bound: probability at least 2^(-j) | `Rules.step_reaches` |
| Theorem 4.2 | the task with the lowest priority, and recovery if every task is lowest once | `Rules.lowest_last`, `Rules.realizer` |
| Proposition 4.3 | complete | `Recovery.output_in_inter`, `Recovery.output_eq_iff` |
| Proposition 4.4 | at most N+1 of the n orders are returned correctly, for fixed random choices | `Scheduler.correct_le` |

`Recovery.output_exists` shows in addition that the algorithm returns an order for every finite, nonempty set of tasks.

## What is not checked

* Lemma 3.1 (random times) and other facts about continuous probability, among them the independence and symmetry
  facts that `Covers.lean` assumes.
* The exponential estimates and union bounds, for example in Appendix A.2 and in Theorems 4.1 and 4.2.
* The average success in Proposition 3.6, the lower bound in Theorem 3.7, and the running time in Theorem 3.3.
* That the C++ and Python programs implement Algorithm 3.2 correctly. The large comparison in `cpp/compare_programs.cpp` uses two C++ implementations.
