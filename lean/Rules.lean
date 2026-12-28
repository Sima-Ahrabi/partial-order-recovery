/-
  Sampling rules: machine-checked proofs of Lemma 2.1, of the inequalities of Lemma 2.2, and of the
  combinatorial steps of Theorem 3.7, Theorem 4.1 and Theorem 4.2.

  Main statements
    Rules.uniform_mono, step_mono, priority_mono   Lemma 2.1 for the three rules
    Rules.two_orders                               Lemma 2.2: e_P + e_Q ≥ (1-d)^N
    Rules.two_orders_uniform                       before equation (2): e_P ≥ (1-d)^N (1-e_Q)
    Rules.free_task                                Proposition 3.6: when a free task follows the chain
    Rules.front_count                              Theorem 3.7, upper bound: under uniform sampling,
                                                   x precedes y with probability at least 1/C_n
    Rules.step_reaches                             Theorem 4.1, upper bound: probability at least 2^(-j)
    Rules.lowest_last                              Theorem 4.2: the task with the lowest priority comes
                                                   after every task incomparable with it
    Rules.realizer                                 Section 4.3: n coordinated runs recover the order
  Not in this file: the logarithms in Lemma 2.2, the union bounds, and the average success in Proposition 3.6.
  Probabilities are exact fractions (`Rat`).  A sequence is a list of tasks without repetitions.
-/
namespace Rules

variable {α β : Type}

/-! ### Fractions and finite sums -/

theorem one_div_anti {a b : Nat} (ha : 0 < a) (h : a ≤ b) : (1 : Rat) / b ≤ 1 / a := by
  have h1 : (0 : Rat) < a := by exact_mod_cast ha
  have h2 : (a : Rat) ≤ b := by exact_mod_cast h
  have h3 : (0 : Rat) < b := by grind
  have e1 : (1 : Rat) / a * a = 1 := Rat.div_mul_cancel (by grind)
  have e2 : (1 : Rat) / b * b = 1 := Rat.div_mul_cancel (by grind)
  refine Rat.le_of_mul_le_mul_right (c := (a : Rat) * b) ?_ (Rat.mul_pos h1 h3)
  generalize (1 : Rat) / a = u at *
  generalize (1 : Rat) / b = v at *
  have l : v * ((a : Rat) * b) = a := by rw [Rat.mul_comm (a : Rat) b, ← Rat.mul_assoc, e2, Rat.one_mul]
  have r : u * ((a : Rat) * b) = b := by rw [← Rat.mul_assoc, e1, Rat.one_mul]
  rw [l, r]; exact h2

theorem one_div_nonneg (a : Nat) : (0 : Rat) ≤ 1 / a := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp [Rat.div_def]
  · have h1 : (0 : Rat) < a := by exact_mod_cast h
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 h1)

/-- sum of f over a list -/
def S (f : β → Rat) : List β → Rat
  | [] => 0
  | b :: l => f b + S f l

theorem S_le {f g : β → Rat} : ∀ l : List β, (∀ b, b ∈ l → f b ≤ g b) → S f l ≤ S g l
  | [], _ => Rat.le_refl
  | b :: l, h => by
      have h1 := h b List.mem_cons_self
      have h2 := S_le l fun c hc => h c (List.mem_cons_of_mem _ hc)
      simp only [S]; grind
theorem S_congr {f g : β → Rat} (l : List β) (h : ∀ b, b ∈ l → f b = g b) : S f l = S g l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [S]; rw [h b List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
theorem S_mul (c : Rat) (f : β → Rat) : ∀ l : List β, S (fun b => c * f b) l = c * S f l
  | [] => by simp only [S]; grind
  | b :: l => by simp only [S]; rw [S_mul c f l]; grind
theorem S_add (f g : β → Rat) : ∀ l : List β, S (fun b => f b + g b) l = S f l + S g l
  | [] => by simp only [S]; grind
  | b :: l => by simp only [S]; rw [S_add f g l]; grind
theorem S_append (f : β → Rat) : ∀ l m : List β, S f (l ++ m) = S f l + S f m
  | [], m => by simp only [S, List.nil_append]; grind
  | b :: l, m => by simp only [S, List.cons_append]; rw [S_append f l m]; grind
theorem S_map {γ : Type} (f : γ → Rat) (g : β → γ) : ∀ l : List β, S f (l.map g) = S (fun b => f (g b)) l
  | [] => rfl
  | b :: l => by simp only [S, List.map_cons]; rw [S_map f g l]
theorem S_nonneg {f : β → Rat} (l : List β) (h : ∀ b, b ∈ l → 0 ≤ f b) : 0 ≤ S f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons b l ih =>
    have h1 := h b List.mem_cons_self
    have h2 := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [S]; grind

theorem mul_mono {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1))

/-- a sum with one weight below 0, some weights doubled: the averaging step in the proof of Theorem 4.1 -/
theorem S_step {c : Rat} (f : β → Rat) (I Y : β → Bool) : ∀ l : List β,
    (∀ b, b ∈ l → (I b = true → 2 * c ≤ f b ∧ Y b = false) ∧ (I b = false → Y b = false → c ≤ f b) ∧ (Y b = true → 0 ≤ f b)) →
    c * ((l.length : Rat) + (l.countP I : Nat)) ≤ S f l + c * (l.countP Y : Nat)
  | [], _ => by simp [S]; grind
  | b :: l, h => by
      have ih := S_step f I Y l fun d hd => h d (List.mem_cons_of_mem _ hd)
      obtain ⟨h1, h2, h3⟩ := h b List.mem_cons_self
      simp only [S, List.length_cons, List.countP_cons]
      cases hI : I b <;> cases hY : Y b
      · have := h2 hI hY; simp only [Rat.natCast_add]; simp; grind
      · have := h3 hY; simp only [Rat.natCast_add]; simp; grind
      · have := h1 hI; simp only [Rat.natCast_add]; simp; grind
      · have := h1 hI; simp [hY] at this

section
open Classical

structure IsOrder (P : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ P x x
  trans : ∀ x y z, P x y → P y z → P x z

/-- the list s respects P: no task comes after a task that requires it -/
def Valid (P : α → α → Prop) : List α → Prop
  | [] => True
  | x :: s => (∀ y, y ∈ s → ¬ P y x) ∧ Valid P s

/-- x comes before y in the list -/
def Before (x y : α) : List α → Prop
  | [] => False
  | z :: s => (z = x ∧ y ∈ s) ∨ Before x y s

/-- x is available: none of the unfinished tasks R is a prerequisite of x -/
def Avail (P : α → α → Prop) (R : List α) (x : α) : Prop := ∀ y, y ∈ R → ¬ P y x

/-- the available tasks among the unfinished tasks R -/
noncomputable def avail (P : α → α → Prop) (R : List α) : List α := R.filter (fun x => decide (Avail P R x))

theorem mem_avail {P : α → α → Prop} {R : List α} {x : α} : x ∈ avail P R ↔ x ∈ R ∧ Avail P R x := by
  simp [avail, List.mem_filter]

theorem valid_avail {P : α → α → Prop} (oP : IsOrder P) {x : α} {s : List α} (h : Valid P (x :: s)) :
    Avail P (x :: s) x := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact oP.irrefl _
  · exact h.1 y hy

/-! ### Lemma 2.1 -/

theorem Valid.mono {P Q : α → α → Prop} (h : ∀ x y, P x y → Q x y) : ∀ s, Valid Q s → Valid P s
  | [], _ => trivial
  | _ :: s, hs => ⟨fun y hy g => hs.1 y hy (h _ _ g), Valid.mono h s hs.2⟩

theorem length_le_of_subset : ∀ (l m : List β), l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, h => by
      have hn' := List.nodup_cons.1 hn
      have ih := length_le_of_subset l (m.erase a) hn'.2 fun x hx =>
        (List.mem_erase_of_ne (fun e : x = a => hn'.1 (by rw [← e]; exact hx))).2 (h x (List.mem_cons_of_mem _ hx))
      have ha := h a List.mem_cons_self
      rw [List.length_erase_of_mem ha] at ih
      have := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

/-- **Lemma 2.1, uniform sampling.**  LP and LQ list all valid sequences of P and of Q on the tasks A.
    Every sequence has probability 1/|LP| under P and 1/|LQ| under Q. -/
theorem uniform_mono {P Q : α → α → Prop} (h : ∀ x y, P x y → Q x y) (A : List α) (LP LQ : List (List α))
    (nQ : LQ.Nodup) (hP : ∀ s, s ∈ LP ↔ s.Perm A ∧ Valid P s) (hQ : ∀ s, s ∈ LQ ↔ s.Perm A ∧ Valid Q s)
    (s : List α) (hs : s ∈ LQ) : (1 : Rat) / LP.length ≤ 1 / LQ.length :=
  one_div_anti (List.length_pos_of_mem hs)
    (length_le_of_subset LQ LP nQ fun t ht => (hP t).2 ⟨((hQ t).1 ht).1, Valid.mono h t ((hQ t).1 ht).2⟩)

/-- probability of the sequence s under step-by-step sampling -/
noncomputable def stepProb (P : α → α → Prop) : List α → Rat
  | [] => 1
  | x :: s => (if Avail P (x :: s) x then 1 / ((avail P (x :: s)).length : Rat) else 0) * stepProb P s

theorem stepProb_nonneg (P : α → α → Prop) : ∀ s, 0 ≤ stepProb P s
  | [] => by simp only [stepProb]; decide
  | x :: s => by
      simp only [stepProb]
      refine Rat.mul_nonneg ?_ (stepProb_nonneg P s)
      split
      · exact one_div_nonneg _
      · exact Rat.le_refl

/-- **Lemma 2.1, step-by-step sampling.** -/
theorem step_mono {P Q : α → α → Prop} (oQ : IsOrder Q) (h : ∀ x y, P x y → Q x y) :
    ∀ s, Valid Q s → stepProb P s ≤ stepProb Q s
  | [], _ => Rat.le_refl
  | x :: s, hs => by
      have aQ := valid_avail oQ hs
      have aP : Avail P (x :: s) x := fun y hy g => aQ y hy (h _ _ g)
      simp only [stepProb, if_pos aQ, if_pos aP]
      refine mul_mono (one_div_nonneg _) (stepProb_nonneg P s) (one_div_anti ?_ ?_) (step_mono oQ h s hs.2)
      · exact List.length_pos_of_mem (mem_avail.2 ⟨List.mem_cons_self, aQ⟩)
      · -- every task that is available under Q is available under P
        have : ∀ (R T : List α), (T.filter (fun x => decide (Avail Q R x))).length ≤ (T.filter (fun x => decide (Avail P R x))).length := by
          intro R T
          induction T with
          | nil => exact Nat.le_refl _
          | cons a T ih =>
            by_cases g : Avail Q R a
            · have g' : Avail P R a := fun y hy k => g y hy (h _ _ k)
              simp only [List.filter_cons, decide_eq_true g, decide_eq_true g', if_true, List.length_cons]; omega
            · by_cases g' : Avail P R a
              · simp only [List.filter_cons, decide_eq_false g, decide_eq_true g', if_true, Bool.false_eq_true, if_false, List.length_cons]; omega
              · simp only [List.filter_cons, decide_eq_false g, decide_eq_false g', Bool.false_eq_true, if_false]; exact ih
        exact this _ _

/-- `Run P rk s`: with the ranking rk, random-priority sampling under P gives the sequence s.
    At every step the available task with the largest rank is taken. -/
def Run (P : α → α → Prop) (rk : α → Nat) : List α → Prop
  | [] => True
  | x :: s => Avail P (x :: s) x ∧ (∀ y, y ∈ s → Avail P (x :: s) y → rk y < rk x) ∧ Run P rk s

/-- **Lemma 2.1, random-priority sampling.**  Every ranking that gives s under P also gives s under Q. -/
theorem priority_mono {P Q : α → α → Prop} (oQ : IsOrder Q) (h : ∀ x y, P x y → Q x y) (rk : α → Nat) :
    ∀ s, Valid Q s → Run P rk s → Run Q rk s
  | [], _, _ => trivial
  | _ :: s, hs, hr => ⟨valid_avail oQ hs, fun y hy g => hr.2.1 y hy fun z hz k => g z hz (h _ _ k), priority_mono oQ h rk s hs.2 hr.2.2⟩

/-- the same for probabilities: Rk is the list of all rankings, each with the same probability -/
theorem priority_prob_mono {P Q : α → α → Prop} (oQ : IsOrder Q) (h : ∀ x y, P x y → Q x y) (s : List α) (hs : Valid Q s) :
    ∀ Rk : List (α → Nat), (Rk.countP fun rk => decide (Run P rk s)) ≤ (Rk.countP fun rk => decide (Run Q rk s)) := by
  intro Rk
  exact List.countP_mono_left fun rk _ g => decide_eq_true (priority_mono oQ h rk s hs (of_decide_eq_true g))

/-! ### Lemma 2.2 -/

/-- all lists of N runs with results in Ω -/
def words (Ω : List β) : Nat → List (List β)
  | 0 => [[]]
  | N + 1 => Ω.flatMap fun a => (words Ω N).map fun l => a :: l

/-- probability of a list of independent runs -/
def prod (p : β → Rat) : List β → Rat
  | [] => 1
  | a :: l => p a * prod p l

theorem prod_nonneg {p : β → Rat} (h : ∀ a, 0 ≤ p a) : ∀ l, 0 ≤ prod p l
  | [] => by simp only [prod]; decide
  | a :: l => Rat.mul_nonneg (h a) (prod_nonneg h l)

theorem S_words (p : β → Rat) (Ω : List β) : ∀ N, S (prod p) (words Ω N) = (S p Ω) ^ N
  | 0 => by simp only [words, S, prod, Rat.pow_zero]; grind
  | N + 1 => by
      have key : ∀ T : List β, S (prod p) (T.flatMap fun a => (words Ω N).map fun l => a :: l) = S p T * S p Ω ^ N := by
        intro T
        induction T with
        | nil => simp only [List.flatMap_nil, S]; grind
        | cons a T ih =>
          rw [List.flatMap_cons, S_append, S_map, ih]
          have : S (fun b => prod p (a :: b)) (words Ω N) = p a * S p Ω ^ N := by
            rw [← S_words p Ω N, ← S_mul]; rfl
          rw [this]; simp only [S]; grind
      rw [words, key, Rat.pow_succ]; grind

/-- the weights p, set to zero outside the event E -/
noncomputable def on (E : β → Prop) (p : β → Rat) (a : β) : Rat := if E a then p a else 0

theorem on_nonneg {E : β → Prop} {p : β → Rat} (h : ∀ a, 0 ≤ p a) (a : β) : 0 ≤ on E p a := by
  unfold on; split
  · exact h a
  · exact Rat.le_refl

theorem prod_on_le {E : β → Prop} {p q : β → Rat} (hp : ∀ a, 0 ≤ p a) (h : ∀ a, E a → p a ≤ q a) (hq : ∀ a, 0 ≤ q a) :
    ∀ l, prod (on E p) l ≤ prod p l ∧ prod (on E p) l ≤ prod q l
  | [] => ⟨Rat.le_refl, Rat.le_refl⟩
  | a :: l => by
      have ih := prod_on_le hp h hq l
      have h0 := on_nonneg (E := E) hp a
      have h1 := prod_nonneg (on_nonneg (E := E) hp) l
      have e1 : on E p a ≤ p a := by unfold on; split; exact Rat.le_refl; exact hp a
      have e2 : on E p a ≤ q a := by
        unfold on; split
        · next g => exact h a g
        · exact hq a
      exact ⟨mul_mono h0 h1 e1 ih.1, mul_mono h0 h1 e2 ih.2⟩

/-- **Lemma 2.2.**  p and q are the distributions of one run under P and under Q.  E is the event "the
    sequence is valid for Q", and `S (on E p) Ω` is 1 - d.  `ret l` is the probability that the method
    returns P on the data l.  The first sum is the probability of not returning P under P (the error e_P).
    The second sum is the probability of returning P under Q (at most the error e_Q). -/
theorem two_orders (Ω : List β) (N : Nat) (p q : β → Rat) (E : β → Prop) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (h : ∀ a, E a → p a ≤ q a) (ret : List β → Rat) (r0 : ∀ l, 0 ≤ ret l) (r1 : ∀ l, ret l ≤ 1) :
    (S (on E p) Ω) ^ N ≤ S (fun l => prod p l * (1 - ret l)) (words Ω N) + S (fun l => prod q l * ret l) (words Ω N) := by
  rw [← S_words, ← S_add]
  refine S_le _ fun l _ => ?_
  obtain ⟨h1, h2⟩ := prod_on_le hp h hq l
  have a1 := Rat.mul_le_mul_of_nonneg_right h1 (c := 1 - ret l) (by have := r1 l; grind)
  have a2 := Rat.mul_le_mul_of_nonneg_right h2 (r0 l)
  grind

/-- **The sharper bound for uniform sampling**, before equation (2).  On E, p is (1-d) times q, and q is
    zero outside E.  `ret l` is now the probability of returning Q, so the sum on the right is 1 - e_Q. -/
theorem two_orders_uniform (Ω : List β) (N : Nat) (p q : β → Rat) (E : β → Prop) (c : Rat) (hp : ∀ a, 0 ≤ p a)
    (h : ∀ a, on E p a = c * q a) (ret : List β → Rat) (r0 : ∀ l, 0 ≤ ret l) :
    c ^ N * S (fun l => prod q l * ret l) (words Ω N) ≤ S (fun l => prod p l * ret l) (words Ω N) := by
  -- all words have length N
  have len : ∀ N l, l ∈ words Ω N → l.length = N := by
    intro N
    induction N with
    | zero => intro l hl; simp [words] at hl; simp [hl]
    | succ N ih =>
      intro l hl
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.1 hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
      simp [ih m hm]
  have pw : ∀ l : List β, prod (on E p) l = c ^ l.length * prod q l := by
    intro l
    induction l with
    | nil => simp only [prod, List.length_nil, Rat.pow_zero]; grind
    | cons a l ih => simp only [prod, List.length_cons, Rat.pow_succ, h, ih]; grind
  rw [← S_mul]
  refine S_le _ fun l hl => ?_
  have e : prod (on E p) l ≤ prod p l := (prod_on_le (q := p) hp (fun _ _ => Rat.le_refl) hp l).1
  rw [pw l, len N l hl] at e
  have := Rat.mul_le_mul_of_nonneg_right e (r0 l)
  grind

/-! ### Theorem 4.2 and the coordinated runs -/

/-- a nonempty selection S from a finite list contains a task without prerequisites in S -/
theorem exists_min {P : α → α → Prop} (oP : IsOrder P) (T : α → Prop) : ∀ (R : List α) (x : α), x ∈ R → T x →
    ∃ z, z ∈ R ∧ T z ∧ ∀ y, y ∈ R → T y → ¬ P y z
  | [], x, hx, _ => (List.not_mem_nil hx).elim
  | a :: R, x, hx, tx => by
      by_cases h : ∃ y, y ∈ R ∧ T y
      · obtain ⟨y, hy, ty⟩ := h
        obtain ⟨z, hz, tz, hm⟩ := exists_min oP T R y hy ty
        by_cases g : T a ∧ P a z
        · refine ⟨a, List.mem_cons_self, g.1, fun y hy ty k => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact oP.irrefl _ k
          · exact hm y hy ty (oP.trans _ _ _ k g.2)
        · refine ⟨z, List.mem_cons_of_mem _ hz, tz, fun y hy ty k => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact g ⟨ty, k⟩
          · exact hm y hy ty k
      · have hxa : x = a := by
          rcases List.mem_cons.1 hx with e | hx
          · exact e
          · exact (h ⟨x, hx, tx⟩).elim
        refine ⟨a, List.mem_cons_self, hxa ▸ tx, fun y hy ty k => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact oP.irrefl _ k
        · exact h ⟨y, hy, ty⟩

/-- **Theorem 4.2, main step.**  If x has the lowest priority, every task that does not require x comes
    before x. -/
theorem lowest_last {P : α → α → Prop} (oP : IsOrder P) (rk : α → Nat) (x : α) : ∀ s, Run P rk s → x ∈ s →
    (∀ z, z ∈ s → z ≠ x → rk x < rk z) → ∀ y, y ∈ s → y ≠ x → ¬ P x y → Before y x s
  | [], _, hx, _, _, _, _, _ => (List.not_mem_nil hx).elim
  | a :: s, hr, hx, low, y, hy, hne, hP => by
      by_cases ha : a = x
      · -- x cannot be the first task: y, or a prerequisite of y, is available and has a higher priority
        obtain ⟨z, hz, tz, hm⟩ := exists_min oP (fun z => z = y ∨ P z y) (a :: s) y hy (Or.inl rfl)
        have zx : z ≠ x := by
          rintro rfl
          rcases tz with e | k
          · exact hne e.symm
          · exact hP k
        have av : Avail P (a :: s) z := by
          intro u hu k
          refine hm u hu (Or.inr ?_) k
          rcases tz with e | k'
          · exact e ▸ k
          · exact oP.trans _ _ _ k k'
        have hz' : z ∈ s := by
          rcases List.mem_cons.1 hz with e | h
          · exact (zx (e.trans ha)).elim
          · exact h
        have h1 := hr.2.1 z hz' av
        have h2 := low z hz zx
        rw [ha] at h1; omega
      · have hx' : x ∈ s := (List.mem_cons.1 hx).resolve_left fun e => ha e.symm
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact Or.inl ⟨rfl, hx'⟩
        · exact Or.inr (lowest_last oP rk x s hr.2.2 hx' (fun z hz => low z (List.mem_cons_of_mem _ hz)) y hy' hne hP)

theorem Run.valid {P : α → α → Prop} {rk : α → Nat} : ∀ s, Run P rk s → Valid P s
  | [], _ => trivial
  | _ :: s, h => ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy), Run.valid s h.2.2⟩

theorem Before.mem {x y : α} : ∀ s, Before x y s → x ∈ s ∧ y ∈ s
  | [], h => h.elim
  | z :: s, h => by
      rcases h with ⟨rfl, h⟩ | h
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ h⟩
      · exact ⟨List.mem_cons_of_mem _ (Before.mem s h).1, List.mem_cons_of_mem _ (Before.mem s h).2⟩

theorem Before.asymm {x y : α} : ∀ s : List α, s.Nodup → Before x y s → ¬ Before y x s
  | [], _, h => h.elim
  | z :: s, hn, h => by
      have hn' := List.nodup_cons.1 hn
      intro g
      rcases h with ⟨rfl, h⟩ | h
      · rcases g with ⟨rfl, g⟩ | g
        · exact hn'.1 h
        · exact hn'.1 (Before.mem s g).2
      · rcases g with ⟨rfl, g⟩ | g
        · exact hn'.1 (Before.mem s h).2
        · exact Before.asymm s hn'.2 h g

/-- a valid sequence shows every dependency -/
theorem Valid.before {P : α → α → Prop} (oP : IsOrder P) {x y : α} (h : P x y) : ∀ s, Valid P s → x ∈ s → y ∈ s → Before x y s
  | [], _, hx, _ => (List.not_mem_nil hx).elim
  | z :: s, hs, hx, hy => by
      rcases List.mem_cons.1 hx with rfl | hx'
      · rcases List.mem_cons.1 hy with e | hy'
        · exact (oP.irrefl _ (e ▸ h : P x x)).elim
        · exact Or.inl ⟨rfl, hy'⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact (hs.1 x hx' h).elim
        · exact Or.inr (Valid.before oP h s hs.2 hx' hy')

/-- **Theorem 4.2 and Section 4.3.**  If every task has the lowest priority in at least one run, the
    intersection order is P.  With n planned runs, task i has the lowest priority in run i. -/
theorem realizer {P : α → α → Prop} (oP : IsOrder P) (A : List α) (runs : List ((α → Nat) × List α))
    (hr : ∀ c, c ∈ runs → Run P c.1 c.2 ∧ c.2.Nodup ∧ ∀ x, x ∈ c.2 ↔ x ∈ A)
    (all : ∀ x, x ∈ A → ∃ c, c ∈ runs ∧ ∀ z, z ∈ c.2 → z ≠ x → c.1 x < c.1 z)
    (x y : α) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : (∀ c, c ∈ runs → Before x y c.2) ↔ P x y := by
  constructor
  · intro h
    refine Classical.byContradiction fun hP => ?_
    obtain ⟨c, hc, low⟩ := all x hx
    obtain ⟨h1, h2, h3⟩ := hr c hc
    exact Before.asymm c.2 h2 (h c hc) (lowest_last oP c.1 x c.2 h1 ((h3 x).2 hx) low y ((h3 y).2 hy) (fun e => hne e.symm) hP)
  · intro h c hc
    obtain ⟨h1, _, h3⟩ := hr c hc
    exact Valid.before oP h c.2 (Run.valid _ h1) ((h3 x).2 hx) ((h3 y).2 hy)

/-- **Proposition 3.6, random priorities.**  D is the chain c_1 < ... < c_k together with the tasks that must
    precede c = c_k.  The task x is free: it has no prerequisites and does not belong to D.  Then x comes
    after c exactly when its priority is below all priorities in D. -/
theorem free_task {P : α → α → Prop} (oP : IsOrder P) (rk : α → Nat) (D : α → Prop) (c x : α) (hc : D c)
    (top : ∀ d, D d → d ≠ c → P d c) (down : ∀ a b, D b → P a b → D a) (hx : ∀ z, ¬ P z x) (xD : ¬ D x) :
    ∀ s, Run P rk s → s.Nodup → c ∈ s → x ∈ s → ((∀ d, d ∈ s → D d → rk x < rk d) ↔ Before c x s)
  | [], _, _, h, _ => (List.not_mem_nil h).elim
  | a :: s, hr, hn, cs, xs => by
      have hn' := List.nodup_cons.1 hn
      have cx : c ≠ x := fun e => xD (e ▸ hc)
      by_cases ax : a = x
      · -- x is chosen now, while some task of D is available
        subst ax
        obtain ⟨z, hz, dz, hm⟩ := exists_min oP D (a :: s) c cs hc
        have zs : z ∈ s := (List.mem_cons.1 hz).resolve_left fun e => xD (e ▸ dz)
        have lt := hr.2.1 z zs fun u hu k => hm u hu (down _ _ dz k) k
        constructor
        · intro h; have := h z hz dz; omega
        · intro h
          rcases h with ⟨e, _⟩ | h
          · exact (cx e.symm).elim
          · exact (hn'.1 (Before.mem s h).2).elim
      · have xs' : x ∈ s := (List.mem_cons.1 xs).resolve_left fun e => ax e.symm
        have lt := hr.2.1 x xs' fun u _ k => hx u k
        by_cases ac : a = c
        · subst ac
          refine ⟨fun _ => Or.inl ⟨rfl, xs'⟩, fun _ d hd dd => ?_⟩
          by_cases e : d = a
          · rw [e]; exact lt
          · exact (hr.1 d hd (top d dd e)).elim
        · have cs' : c ∈ s := (List.mem_cons.1 cs).resolve_left fun e => ac e.symm
          have ih := free_task oP rk D c x hc top down hx xD s hr.2.2 hn'.2 cs' xs'
          constructor
          · exact fun h => Or.inr (ih.1 fun d hd => h d (List.mem_cons_of_mem _ hd))
          · intro h d hd dd
            rcases List.mem_cons.1 hd with rfl | hd
            · exact lt
            · rcases h with ⟨e, _⟩ | h
              · exact (ac e).elim
              · exact ih.2 h d hd dd

/-! ### Theorem 4.1, upper bound -/

/-- Step-by-step sampling with the unfinished tasks R: the probability that all unfinished tasks of I are
    completed before y is chosen.  (n is a bound on the number of remaining steps.) -/
noncomputable def reach (P : α → α → Prop) (I : α → Prop) (y : α) : Nat → List α → Rat
  | 0, R => if ∃ z, z ∈ R ∧ I z then 0 else 1
  | n + 1, R => if ∃ z, z ∈ R ∧ I z then
      S (fun z => if z = y then 0 else reach P I y n (R.erase z)) (avail P R) / ((avail P R).length : Rat) else 1

theorem half_pow_pos (k : Nat) : (0 : Rat) < (1 / 2) ^ k := Rat.pow_pos (by grind)

theorem countP_erase_add (f : α → Bool) (a : α) : ∀ l : List α, a ∈ l →
    (l.erase a).countP f + (if f a = true then 1 else 0) = l.countP f
  | [], h => (List.not_mem_nil h).elim
  | b :: l, h => by
      by_cases e : b = a
      · subst e; simp [List.countP_cons]
      · have ih := countP_erase_add f a l ((List.mem_cons.1 h).resolve_left fun g => e g.symm)
        rw [List.erase_cons_tail (by simpa using e), List.countP_cons, List.countP_cons]; omega

/-- **Theorem 4.1, induction.**  I contains all prerequisites of its tasks, and y is not in I.  If r tasks
    of I are unfinished, they are completed before y with probability at least 2^(-r). -/
theorem step_reaches {P : α → α → Prop} (oP : IsOrder P) (I : α → Prop) (y : α) (hy : ¬ I y)
    (down : ∀ a b, I b → P a b → I a) : ∀ (n : Nat) (R : List α), R.length ≤ n → R.Nodup →
    ((1 : Rat) / 2) ^ (R.countP fun z => decide (I z)) ≤ reach P I y n R := by
  intro n
  induction n with
  | zero =>
      intro R hR _
      have : R = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hR)
      subst this; simp [reach]
  | succ n ih =>
      intro R hR nd
      by_cases h : ∃ z, z ∈ R ∧ I z
      · obtain ⟨z0, hz0, iz0⟩ := h
        simp only [reach, if_pos (show ∃ z, z ∈ R ∧ I z from ⟨z0, hz0, iz0⟩)]
        -- some task of I is available
        obtain ⟨z, hz, iz, hm⟩ := exists_min oP I R z0 hz0 iz0
        have az : z ∈ avail P R := mem_avail.2 ⟨hz, fun u hu k => hm u hu (down _ _ iz k) k⟩
        have ndA : (avail P R).Nodup := nd.filter _
        have hpos : 0 < R.countP fun z => decide (I z) := List.countP_pos_iff.2 ⟨z, hz, decide_eq_true iz⟩
        obtain ⟨k, hk⟩ : ∃ k, (R.countP fun z => decide (I z)) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        have cpos := half_pow_pos (k + 1)
        have step := S_step (c := ((1 : Rat) / 2) ^ (k + 1))
          (fun z => if z = y then 0 else reach P I y n (R.erase z)) (fun z => decide (I z)) (fun z => decide (z = y)) (avail P R) (by
            intro b hb
            have hbR := (mem_avail.1 hb).1
            have len : (R.erase b).length ≤ n := by rw [List.length_erase_of_mem hbR]; omega
            have := ih (R.erase b) len (nd.erase b)
            have ce := countP_erase_add (fun z => decide (I z)) b R hbR
            rw [hk] at ce
            refine ⟨fun hI => ?_, fun hI hY => ?_, fun hY => ?_⟩
            · have iI := of_decide_eq_true hI
              have ne : b ≠ y := fun e => hy (e ▸ iI)
              refine ⟨?_, decide_eq_false ne⟩
              rw [if_neg ne]
              rw [if_pos hI] at ce
              rw [Nat.add_right_cancel ce] at this
              refine Rat.le_trans ?_ this
              rw [Rat.pow_succ]; grind
            · have iI := of_decide_eq_false hI
              rw [if_neg (of_decide_eq_false hY)]
              rw [if_neg (by rw [hI]; decide), Nat.add_zero] at ce
              rw [ce] at this
              exact this
            · rw [if_pos (of_decide_eq_true hY)]; exact Rat.le_refl)
        have cI : 1 ≤ (avail P R).countP fun z => decide (I z) := List.countP_pos_iff.2 ⟨z, az, decide_eq_true iz⟩
        have cY : ((avail P R).countP fun z => decide (z = y)) ≤ 1 := by
          have h1 : ∀ l : List α, l.Nodup → (l.countP fun z => decide (z = y)) ≤ 1 := by
            intro l hl
            induction l with
            | nil => exact Nat.zero_le _
            | cons a l ih2 =>
              have hl' := List.nodup_cons.1 hl
              rw [List.countP_cons]
              by_cases e : a = y
              · have : (l.countP fun z => decide (z = y)) = 0 :=
                  List.countP_eq_zero.2 fun u hu g => hl'.1 (by rw [e, ← of_decide_eq_true g]; exact hu)
                rw [this]; split <;> omega
              · have := ih2 hl'.2
                simp only [decide_eq_false e, Bool.false_eq_true, if_false]; omega
          exact h1 _ ndA
        have lpos : (0 : Rat) < (avail P R).length := by exact_mod_cast List.length_pos_of_mem az
        have cI' : (1 : Rat) ≤ ((avail P R).countP fun z => decide (I z) : Nat) := by exact_mod_cast cI
        have cY' : (((avail P R).countP fun z => decide (z = y) : Nat) : Rat) ≤ 1 := by exact_mod_cast cY
        have m1 := Rat.mul_le_mul_of_nonneg_left cI' (Rat.le_of_lt cpos)
        have m2 := Rat.mul_le_mul_of_nonneg_left cY' (Rat.le_of_lt cpos)
        rw [hk]
        refine Rat.le_of_mul_le_mul_right (c := ((avail P R).length : Rat)) ?_ lpos
        rw [Rat.div_mul_cancel (fun e => by rw [e] at lpos; exact absurd lpos (by decide))]
        grind
      · have e : (R.countP fun z => decide (I z)) = 0 :=
          List.countP_eq_zero.2 fun u hu g => h ⟨u, hu, of_decide_eq_true g⟩
        simp only [reach, if_neg h, e, Rat.pow_zero]; exact Rat.le_refl

/-! ### Theorem 3.7, upper bound -/

/-- binomial coefficients -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      show choose n k + choose n (k + 1) = 0
      rw [choose_eq_zero n k (by omega), choose_eq_zero n (k + 1) (by omega)]

/-- (k+1) binom(n,k+1) = (n-k) binom(n,k) -/
theorem choose_step : ∀ n k, k ≤ n → (k + 1) * choose n (k + 1) = (n - k) * choose n k
  | 0, k, h => by have : k = 0 := by omega
                  subst this; rfl
  | n + 1, 0, _ => by
      have ih := choose_step n 0 (Nat.zero_le _)
      show (0 + 1) * (choose n 0 + choose n (0 + 1)) = (n + 1 - 0) * choose (n + 1) 0
      have e : choose (n + 1) 0 = 1 := rfl
      rw [choose_zero_right] at ih
      rw [e, choose_zero_right, Nat.mul_add]; omega
  | n + 1, k + 1, h => by
      show (k + 1 + 1) * (choose n (k + 1) + choose n (k + 1 + 1)) = (n + 1 - (k + 1)) * (choose n k + choose n (k + 1))
      have i1 := choose_step n k (by omega)
      have e : n + 1 - (k + 1) = n - k := by omega
      rw [e, Nat.mul_add, Nat.mul_add, ← i1]
      by_cases g : k + 1 ≤ n
      · have i2 := choose_step n (k + 1) g
        rw [i2, ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      · have e2 : n - k = 0 := by omega
        rw [choose_eq_zero n (k + 1) (by omega), choose_eq_zero n (k + 1 + 1) (by omega), e2]; simp

/-- the largest binomial coefficient is the central one, C_n -/
theorem choose_le_central (n k : Nat) : choose n k ≤ choose n (n / 2) := by
  have up : ∀ k, k + 1 ≤ n / 2 → choose n k ≤ choose n (k + 1) := by
    intro k h
    have e := choose_step n k (by omega)
    refine Nat.le_of_mul_le_mul_left (c := k + 1) ?_ (Nat.succ_pos k)
    have g : k + 1 ≤ n - k := by omega
    rw [e]; exact Nat.mul_le_mul_right _ g
  have down : ∀ k, n / 2 ≤ k → choose n (k + 1) ≤ choose n k := by
    intro k h
    by_cases g : k ≤ n
    · have e := choose_step n k g
      refine Nat.le_of_mul_le_mul_left (c := k + 1) ?_ (Nat.succ_pos k)
      have g' : n - k ≤ k + 1 := by omega
      rw [e]; exact Nat.mul_le_mul_right _ g'
    · rw [choose_eq_zero n (k + 1) (by omega)]; exact Nat.zero_le _
  by_cases h : k ≤ n / 2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have : ∀ d k, n / 2 = k + d → choose n k ≤ choose n (n / 2) := by
      intro d
      induction d with
      | zero => intro k h; rw [h]; exact Nat.le_refl _
      | succ d ih => intro k h; exact Nat.le_trans (up k (by omega)) (ih (k + 1) (by omega))
    exact this d k hd
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have : ∀ d k, k = n / 2 + d → choose n k ≤ choose n (n / 2) := by
      intro d
      induction d with
      | zero => intro k h; rw [h]; exact Nat.le_refl _
      | succ d ih => intro k h; rw [h]; exact Nat.le_trans (down (n / 2 + d) (by omega)) (ih _ rfl)
    exact this d k hd

/-- all words of n true/false letters with exactly j letters true -/
def masks : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (masks n 0).map (false :: ·)
  | n + 1, j + 1 => (masks n j).map (true :: ·) ++ (masks n (j + 1)).map (false :: ·)

theorem masks_length : ∀ n j, (masks n j).length = choose n j
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by simp [masks, masks_length n 0, choose_zero_right]
  | n + 1, j + 1 => by simp [masks, masks_length n j, masks_length n (j + 1), choose]

theorem mem_masks : ∀ b : List Bool, b ∈ masks b.length (b.countP id)
  | [] => by simp [masks]
  | true :: b => by
      have := mem_masks b
      simp [masks]; exact this
  | false :: b => by
      have := mem_masks b
      cases h : b.countP id with
      | zero => rw [h] at this; simp [masks, h]; exact this
      | succ j => rw [h] at this; simp [masks, h]; exact this

/-- move the tasks with f = true to the front and keep the order inside the two groups -/
def front (f : α → Bool) (s : List α) : List α := s.filter f ++ s.filter (fun z => !f z)

theorem Valid.append {P : α → α → Prop} : ∀ s t, Valid P s → Valid P t → (∀ a b, a ∈ s → b ∈ t → ¬ P b a) → Valid P (s ++ t)
  | [], _, _, ht, _ => ht
  | x :: s, t, hs, ht, h => ⟨fun y hy => (List.mem_append.1 hy).elim (hs.1 y) (h x y List.mem_cons_self),
      Valid.append s t hs.2 ht fun a b ha hb => h a b (List.mem_cons_of_mem _ ha) hb⟩

theorem Valid.filter {P : α → α → Prop} (f : α → Bool) : ∀ s, Valid P s → Valid P (s.filter f)
  | [], _ => trivial
  | x :: s, h => by
      by_cases g : f x = true
      · rw [List.filter_cons_of_pos g]; exact ⟨fun y hy => h.1 y (List.mem_filter.1 hy).1, Valid.filter f s h.2⟩
      · rw [List.filter_cons_of_neg g]; exact Valid.filter f s h.2

theorem front_valid {P : α → α → Prop} (f : α → Bool) (down : ∀ a b, f b = true → P a b → f a = true) (s : List α)
    (h : Valid P s) : Valid P (front f s) := by
  refine Valid.append _ _ (h.filter _) (h.filter _) fun x y hx hy k => ?_
  have h1 := down _ _ (List.mem_filter.1 hx).2 k
  have h2 := (List.mem_filter.1 hy).2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem front_perm (f : α → Bool) (s : List α) : (front f s).Perm s := List.filter_append_perm f s

theorem before_append {x y : α} : ∀ s t : List α, x ∈ s → y ∈ t → Before x y (s ++ t)
  | [], _, h, _ => (List.not_mem_nil h).elim
  | z :: s, t, h, hy => by
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ⟨rfl, List.mem_append.2 (Or.inr hy)⟩
      · exact Or.inr (before_append s t h hy)

/-- the original sequence is determined by the new one and by the positions of the moved tasks -/
theorem merge_inj (f : α → Bool) : ∀ s t : List α, s.map f = t.map f → s.filter f = t.filter f →
    s.filter (fun z => !f z) = t.filter (fun z => !f z) → s = t
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: s, b :: t, h, h1, h2 => by
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      cases fa : f a
      · have fb : f b = false := h.1 ▸ fa
        simp only [List.filter_cons, fa, fb, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.cons.injEq] at h1 h2
        rw [h2.1, merge_inj f s t h.2 h1 h2.2]
      · have fb : f b = true := h.1 ▸ fa
        simp only [List.filter_cons, fa, fb, Bool.not_true, Bool.false_eq_true, if_true, if_false, List.cons.injEq] at h1 h2
        rw [h1.1, merge_inj f s t h.2 h1.2 h2]

theorem nodup_map {γ : Type} (f : β → γ) : ∀ l : List β, l.Nodup → (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hn, h => by
      have hn' := List.nodup_cons.1 hn
      rw [List.map_cons]
      refine List.nodup_cons.2 ⟨fun g => ?_, nodup_map f l hn'.2 fun b c hb hc => h b c (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc)⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 g
      have : b = a := h b a (List.mem_cons_of_mem _ hb) List.mem_cons_self e
      exact hn'.1 (this ▸ hb)

theorem pairs_length {γ : Type} (m : List γ) : ∀ l : List β, (l.flatMap fun a => m.map fun b => (a, b)).length = l.length * m.length
  | [] => by simp
  | a :: l => by rw [List.flatMap_cons, List.length_append, pairs_length m l, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **Theorem 3.7, upper bound.**  L lists all valid sequences of P on the n tasks A.  If x does not
    require y, at least the fraction 1/C_n of them puts x before y, where C_n = binom(n, n/2). -/
theorem front_count {P : α → α → Prop} (oP : IsOrder P) (A : List α) (L : List (List α)) (nL : L.Nodup)
    (hL : ∀ s, s ∈ L ↔ s.Perm A ∧ Valid P s) (x y : α) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hP : ¬ P y x) :
    L.length ≤ (L.filter fun s => decide (Before x y s)).length * choose A.length (A.length / 2) := by
  -- the moved tasks: x and all its prerequisites
  obtain ⟨f, hf⟩ : ∃ f : α → Bool, ∀ z, f z = true ↔ (z = x ∨ P z x) := ⟨fun z => decide (z = x ∨ P z x), fun z => by simp⟩
  have down : ∀ a b, f b = true → P a b → f a = true := by
    intro a b hb k
    rcases (hf b).1 hb with rfl | hb
    · exact (hf a).2 (Or.inr k)
    · exact (hf a).2 (Or.inr (oP.trans _ _ _ k hb))
  let g : List α → List α × List Bool := fun s => (front f s, s.map f)
  have inj : ∀ s t, s ∈ L → t ∈ L → g s = g t → s = t := by
    intro s t hs ht e
    have e1 : front f s = front f t := congrArg Prod.fst e
    have e2 : s.map f = t.map f := congrArg Prod.snd e
    have len : (s.filter f).length = (t.filter f).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, ((hL s).1 hs).1.countP_eq, ((hL t).1 ht).1.countP_eq]
    obtain ⟨g1, g2⟩ := List.append_inj e1 len
    exact merge_inj f s t e2 g1 g2
  have key := length_le_of_subset (L.map g)
    ((L.filter fun s => decide (Before x y s)).flatMap fun a => (masks A.length (A.countP f)).map fun b => (a, b))
    (nodup_map g L nL inj) (by
      intro c hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      obtain ⟨p, v⟩ := (hL s).1 hs
      refine List.mem_flatMap.2 ⟨front f s, List.mem_filter.2 ⟨(hL _).2 ⟨(front_perm f s).trans p, front_valid f down s v⟩, decide_eq_true ?_⟩, ?_⟩
      · refine before_append _ _ (List.mem_filter.2 ⟨p.mem_iff.2 hx, (hf x).2 (Or.inl rfl)⟩) (List.mem_filter.2 ⟨p.mem_iff.2 hy, ?_⟩)
        cases h : f y
        · rfl
        · rcases (hf y).1 h with e | k
          · exact (hne e.symm).elim
          · exact (hP k).elim
      · refine List.mem_map.2 ⟨s.map f, ?_, rfl⟩
        have := mem_masks (s.map f)
        rw [List.length_map, List.countP_map, p.length_eq] at this
        have e : s.countP (id ∘ f) = A.countP f := p.countP_eq _
        rw [e] at this; exact this)
  rw [List.length_map, pairs_length, masks_length] at key
  exact Nat.le_trans key (Nat.mul_le_mul_left _ (choose_le_central _ _))

end
end Rules

#print axioms Rules.uniform_mono
#print axioms Rules.step_mono
#print axioms Rules.priority_mono
#print axioms Rules.two_orders
#print axioms Rules.two_orders_uniform
#print axioms Rules.lowest_last
#print axioms Rules.realizer
#print axioms Rules.free_task
#print axioms Rules.step_reaches
#print axioms Rules.front_count
