/-
  Appendix A.2 and Section 3.5: machine-checked small steps of the proof that the three events are likely.

    Events.swap_half     (E1): of the words with different first and last letters, at most half have a
                         given number of letters of the first kind among the first k positions
    Events.pair_bound    (E2): 1{W=0} 2^D ≤ 1 + D - W for every pair of runs
    Events.convex        (E3): 4^(-H) ≤ 1 - 3H/4 for H = D/2, D = 0, 1, 2
    Events.half_runs, Events.pairs_ge, Events.total   the elementary estimates
  Times are fractions here.  The proofs only use that they are linearly ordered.
-/
namespace Events

/-! ### Event (E2) and (E3) -/

/-- X₁,Y₁ are the times of x and y in the first run, X₂,Y₂ in the second run -/
theorem pair_bound (X₁ Y₁ X₂ Y₂ : Rat) (W D : Nat)
    (hW : W = (if X₁ > Y₁ then 1 else 0) + (if X₂ > Y₂ then 1 else 0))
    (hD : D = (if X₁ > Y₂ then 1 else 0) + (if X₂ > Y₁ then 1 else 0)) :
    (if W = 0 then 2 ^ D else 0) + W ≤ 1 + D := by
  subst hW hD
  by_cases h1 : X₁ > Y₁ <;> by_cases h2 : X₂ > Y₂ <;> by_cases h3 : X₁ > Y₂ <;> by_cases h4 : X₂ > Y₁ <;>
    simp [h1, h2, h3, h4] <;> grind

theorem convex (D : Nat) (h : D ≤ 2) : ((1 : Rat) / 2) ^ D ≤ 1 - 3 * (D : Rat) / 8 := by
  have : D = 0 ∨ D = 1 ∨ D = 2 := by omega
  rcases this with rfl | rfl | rfl
  · simp; grind
  · simp; grind
  · simp [Rat.pow_succ]; grind

/-! ### Event (E1) -/

/-- exchange the first and the last letter -/
def swapEnds : List Bool → List Bool
  | [] => []
  | p :: l => match l.getLast? with
    | none => [p]
    | some q => q :: (l.dropLast ++ [p])

theorem swapEnds_eq (p q : Bool) (l : List Bool) : swapEnds (p :: (l ++ [q])) = q :: (l ++ [p]) := by
  simp [swapEnds]

/-- the exchange changes the number of letters `true` among the first k positions -/
theorem swap_changes (p q : Bool) (l : List Bool) (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ l.length + 1) (hne : p ≠ q) :
    ((p :: (l ++ [q])).take k).countP id ≠ ((q :: (l ++ [p])).take k).countP id := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : ∀ r : Bool, (l ++ [r]).take j = l.take j := fun r => List.take_append_of_le_length (by omega)
  simp only [List.take_succ_cons, List.countP_cons, e]
  cases p <;> cases q <;> simp at hne ⊢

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

theorem nodup_map {β γ : Type} (f : β → γ) : ∀ l : List β, l.Nodup → (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hn, h => by
      have hn' := List.nodup_cons.1 hn
      rw [List.map_cons]
      refine List.nodup_cons.2 ⟨fun g => ?_, nodup_map f l hn'.2 fun b c hb hc => h b c (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc)⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 g
      have : b = a := h b a (List.mem_cons_of_mem _ hb) List.mem_cons_self e
      exact hn'.1 (this ▸ hb)

/-- L lists words of length u whose first and last letters differ, and with every word also the word with
    exchanged ends.  For 1 ≤ k < u, at most half of L has exactly t letters `true` in the first k positions. -/
theorem swap_half (L : List (List Bool)) (nL : L.Nodup) (u k t : Nat) (h1 : 1 ≤ k) (h2 : k < u)
    (hL : ∀ w, w ∈ L → ∃ p q l, p ≠ q ∧ w = p :: (l ++ [q]) ∧ l.length + 2 = u)
    (cl : ∀ w, w ∈ L → swapEnds w ∈ L) : 2 * L.countP (fun w => (w.take k).countP id == t) ≤ L.length := by
  let G : List Bool → Bool := fun w => (w.take k).countP id == t
  have hG : ∀ w, G w = ((w.take k).countP id == t) := fun _ => rfl
  have key := length_le_of_subset ((L.filter G).map swapEnds) (L.filter fun w => !G w)
    (nodup_map _ _ (nL.filter _) (by
      intro a b ha hb e
      obtain ⟨p, q, l, _, rfl, _⟩ := hL a (List.mem_filter.1 ha).1
      obtain ⟨p', q', l', _, rfl, _⟩ := hL b (List.mem_filter.1 hb).1
      rw [swapEnds_eq, swapEnds_eq, List.cons.injEq] at e
      obtain ⟨e1, e2⟩ := e
      obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl
      rw [List.cons.injEq] at e4
      rw [e1, e3, e4.1])) (by
      intro c hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
      obtain ⟨w1, w2⟩ := List.mem_filter.1 hw
      refine List.mem_filter.2 ⟨cl w w1, ?_⟩
      obtain ⟨p, q, l, hne, rfl, hl⟩ := hL w w1
      rw [swapEnds_eq, hG]
      rw [hG] at w2
      have := swap_changes p q l k h1 (by omega) hne
      simp only [beq_iff_eq] at w2
      rw [w2] at this
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact fun e => this e.symm)
  have sp : (L.filter G).length + (L.filter fun w => !G w).length = L.length := by
    have := (List.filter_append_perm G L).length_eq
    rwa [List.length_append] at this
  rw [List.length_map] at key
  rw [List.countP_eq_length_filter]
  show 2 * (L.filter G).length ≤ L.length
  omega

/-! ### Elementary estimates -/

/-- ac ≥ u - 1 for u = a + c -/
theorem pairs_ge (a c : Nat) (ha : 1 ≤ a) (hc : 1 ≤ c) : a + c - 1 ≤ a * c := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have : (a' + 1) * (c' + 1) = a' * c' + a' + c' + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
  rw [this]; omega

/-- M = ⌊N/2⌋ ≥ 0.49 N when N > 49 -/
theorem half_runs (N : Nat) (h : 49 < N) : 49 * N ≤ 100 * (N / 2) := by omega

/-- n²/2 + n(n-1) + n(n-1)/2 < 2n², multiplied by 2 -/
theorem total (n : Nat) (h : 1 ≤ n) : n * n + 2 * (n * (n - 1)) + n * (n - 1) < 4 * (n * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by rw [Nat.mul_add]; omega
  rw [this]; omega

end Events
#print axioms Events.pair_bound
#print axioms Events.convex
#print axioms Events.swap_half
#print axioms Events.pairs_ge
#print axioms Events.half_runs
#print axioms Events.total
