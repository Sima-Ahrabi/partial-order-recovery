/-
  Proposition 4.4: machine-checked proof of its main step.

  Tasks: z_1, ..., z_m (written `some i`) and y (written `none`), so n = m + 1.
  Orders: Q (written `none`), in which y requires all z_j, and P_i (written `some i`), in which y requires
  all z_j except z_i.  These are n orders.

  The random choices of the scheduler and of the observer are fixed.  Then the scheduler is a function σ of
  the earlier runs, the current run and the set of available tasks, and the observer is a function `out` of
  all runs, with the available sets that were seen.

  Scheduler.correct_le   after N runs, the observer is correct on at most N + 1 of the n orders.

  The step from here to N ≥ (1-δ) n - 1 is the average over the random choices.  It is not in this file.
-/
namespace Scheduler

variable {m : Nat}

abbrev Task (m : Nat) := Option (Fin m)
/-- one step of a run: the set of available tasks that was seen, and the chosen task -/
abbrev Step (m : Nat) := (Task m → Prop) × Task m

/-- under the order o, task t is available when the tasks in d are completed -/
def Avail (o : Option (Fin m)) (d : List (Task m)) (t : Task m) : Prop :=
  t ∉ d ∧ (t = none → ∀ j, o ≠ some j → some j ∈ d)

/-- k further steps of the current run c -/
def steps (σ : List (List (Step m)) → List (Step m) → (Task m → Prop) → Task m) (o : Option (Fin m))
    (past : List (List (Step m))) : Nat → List (Step m) → List (Step m)
  | 0, c => c
  | k + 1, c =>
      let av := Avail o (c.map Prod.snd)
      steps σ o past k (c ++ [(av, σ past c av)])

/-- N complete runs; the scheduler can use all earlier runs -/
def runs (σ : List (List (Step m)) → List (Step m) → (Task m → Prop) → Task m) (o : Option (Fin m)) : Nat → List (List (Step m))
  | 0 => []
  | N + 1 => runs σ o N ++ [steps σ o (runs σ o N) (m + 1) []]

/-- in the run r there is a moment at which z_i is the only unfinished z task -/
def LastZ (r : List (Step m)) (i : Fin m) : Prop :=
  ∃ c, c <+: r ∧ some i ∉ c.map Prod.snd ∧ ∀ j, j ≠ i → some j ∈ c.map Prod.snd

/-- at most one z task can be the last one -/
theorem lastZ_unique {r : List (Step m)} {i j : Fin m} (h : LastZ r i) (g : LastZ r j) : i = j := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨d, hd, g1, g2⟩ := g
  rcases List.prefix_or_prefix_of_prefix hc hd with k | k
  · exact g1 ((k.map Prod.snd).subset (h2 j fun e => hne e.symm))
  · exact h1 ((k.map Prod.snd).subset (g2 i hne))

/-- the available sets of P_i and Q differ only when z_i is the only unfinished z task -/
theorem avail_same (i : Fin m) (d : List (Task m)) (h : ¬ (some i ∉ d ∧ ∀ j, j ≠ i → some j ∈ d)) :
    Avail (some i) d = Avail none d := by
  funext t
  refine propext ⟨fun ⟨a, b⟩ => ⟨a, fun e j _ => ?_⟩, fun ⟨a, b⟩ => ⟨a, fun e j _ => b e j (fun k => by cases k)⟩⟩
  by_cases g : j = i
  · subst g
    refine Classical.byContradiction fun hn => h ⟨hn, fun k hk => b e k fun e' => hk (Option.some.inj e').symm⟩
  · exact b e j fun e' => g (Option.some.inj e').symm

theorem steps_prefix (σ) (o : Option (Fin m)) (past) : ∀ k c, c <+: steps σ o past k c
  | 0, c => List.prefix_refl c
  | k + 1, c => (List.prefix_append c _).trans (steps_prefix σ o past k _)

/-- if z_i is never the last z task under Q, a run under P_i is identical -/
theorem steps_same (σ) (i : Fin m) (past) : ∀ k c, ¬ LastZ (steps σ none past k c) i →
    steps σ (some i) past k c = steps σ none past k c
  | 0, _, _ => rfl
  | k + 1, c, h => by
      have e : Avail (some i) (c.map Prod.snd) = Avail none (c.map Prod.snd) :=
        avail_same i _ fun g => h ⟨c, (List.prefix_append c _).trans (steps_prefix σ none past k _), g.1, g.2⟩
      simp only [steps, e]
      exact steps_same σ i past k _ h

theorem runs_same (σ) (i : Fin m) : ∀ N, (∀ r, r ∈ runs σ none N → ¬ LastZ r i) → runs σ (some i) N = runs σ none N
  | 0, _ => rfl
  | N + 1, h => by
      have ih := runs_same σ i N fun r hr => h r (List.mem_append.2 (Or.inl hr))
      simp only [runs, ih]
      rw [steps_same σ i _ _ _ (h _ (List.mem_append.2 (Or.inr List.mem_cons_self)))]

theorem runs_length (σ) (o : Option (Fin m)) : ∀ N, (runs σ o N).length = N
  | 0 => rfl
  | N + 1 => by simp [runs, runs_length σ o N]

theorem length_le_of_subset {β : Type} [DecidableEq β] : ∀ (l k : List β), l.Nodup → (∀ x, x ∈ l → x ∈ k) → l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, hn, h => by
      have hn' := List.nodup_cons.1 hn
      have ih := length_le_of_subset l (k.erase a) hn'.2 fun x hx =>
        (List.mem_erase_of_ne (fun e : x = a => hn'.1 (by rw [← e]; exact hx))).2 (h x (List.mem_cons_of_mem _ hx))
      have ha := h a List.mem_cons_self
      rw [List.length_erase_of_mem ha] at ih
      have := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

open Classical in
/-- **Proposition 4.4, main step.**  C is any list of different orders on which the observer is correct
    after N runs.  Then C contains at most N + 1 of the n orders. -/
theorem correct_le (σ : List (List (Step m)) → List (Step m) → (Task m → Prop) → Task m)
    (out : List (List (Step m)) → Option (Fin m)) (N : Nat) (C : List (Option (Fin m))) (hC : C.Nodup)
    (h : ∀ o, o ∈ C → out (runs σ o N) = o) : C.length ≤ N + 1 := by
  let last : List (Step m) → Option (Fin m) := fun r => if g : ∃ i, LastZ r i then some (Classical.choose g) else none
  have key : ∀ o, o ∈ C → o ∈ out (runs σ none N) :: (runs σ none N).map last := by
    intro o ho
    cases o with
    | none => rw [h none ho]; exact List.mem_cons_self
    | some i =>
      by_cases g : ∃ r, r ∈ runs σ none N ∧ LastZ r i
      · obtain ⟨r, hr, hi⟩ := g
        refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, hr, ?_⟩)
        have ex : ∃ i, LastZ r i := ⟨i, hi⟩
        simp only [last, dif_pos ex]
        exact congrArg some (lastZ_unique (Classical.choose_spec ex) hi)
      · have e := runs_same σ i N fun r hr k => g ⟨r, hr, k⟩
        have := h (some i) ho
        rw [e] at this; rw [this]; exact List.mem_cons_self
  have := length_le_of_subset C _ hC key
  simpa [runs_length] using this

end Scheduler
#print axioms Scheduler.correct_le
