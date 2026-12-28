/-
  Lemma 3.5 (Covers): machine-checked steps.

  The lemma.  P is a series-parallel order on m tasks, and x < y is a cover (no task lies between them).
  T and T' are the random times of two independent uniform runs.  Then Pr[T_x > T'_y] ≥ 1/(2(m+1)).

  Step 1   Cover.SP.two_blocks      x is maximal in A, y is minimal in B, and every task outside A and B
                                    has the same relation to all tasks of A and B
           Cover.SP.two_blocks_par  if P is a parallel composition, |A| + |B| ≤ m - 1
           (The file uses binary series compositions.  So A and B can contain several consecutive parts of
           the paper.  The argument is the same, because only |A| + |B| ≤ m is needed.)
  Step 2   Cover.tail_compare       a uniform time on (c,v) has a larger upper tail than one on (l,v), l ≤ c
  Step 3   Cover.cover_bound        2(d+1)d² Pr[Z in A, Z' in B, Z' < Z] ≥ ab, where a = |A|, b = |B|, d = a+b
           Cover.last_step          the same fact in the form Pr[Y' < X] ≥ 1/(2(d+1))

  NOT proved here: the facts about independent uniform times.  They are the hypotheses of the structure
  `Model` below (exchangeable points, exchange of the two runs, independence of the two runs).
-/
namespace Cover

/-! ## Step 1: the two blocks -/

inductive SP (α : Type) where
  | leaf : α → SP α
  | ser  : SP α → SP α → SP α
  | par  : SP α → SP α → SP α

namespace SP
variable {α : Type}

def mem : SP α → α → Prop
  | leaf a, x => x = a
  | ser l r, x => mem l x ∨ mem r x
  | par l r, x => mem l x ∨ mem r x

/-- the order of the tree: in `ser l r` everything in l is before everything in r -/
def lt : SP α → α → α → Prop
  | leaf _, _, _ => False
  | ser l r, x, y => (mem l x ∧ mem r y) ∨ lt l x y ∨ lt r x y
  | par l r, x, y => lt l x y ∨ lt r x y

/-- no element occurs twice -/
def ok : SP α → Prop
  | leaf _ => True
  | ser l r => ok l ∧ ok r ∧ ∀ x, ¬ (mem l x ∧ mem r x)
  | par l r => ok l ∧ ok r ∧ ∀ x, ¬ (mem l x ∧ mem r x)

def size : SP α → Nat
  | leaf _ => 1
  | ser l r => size l + size r
  | par l r => size l + size r

theorem size_pos : ∀ t : SP α, 1 ≤ size t
  | leaf _ => Nat.le_refl 1
  | ser l r => by have := size_pos l; simp only [size]; omega
  | par l r => by have := size_pos l; simp only [size]; omega

theorem lt_mem : ∀ (t : SP α) {x y : α}, lt t x y → mem t x ∧ mem t y
  | leaf _, _, _, h => h.elim
  | ser l r, x, y, h => by
      rcases h with ⟨h1, h2⟩ | h | h
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inl (lt_mem l h).1, Or.inl (lt_mem l h).2⟩
      · exact ⟨Or.inr (lt_mem r h).1, Or.inr (lt_mem r h).2⟩
  | par l r, x, y, h => by
      rcases h with h | h
      · exact ⟨Or.inl (lt_mem l h).1, Or.inl (lt_mem l h).2⟩
      · exact ⟨Or.inr (lt_mem r h).1, Or.inr (lt_mem r h).2⟩

/-- what Step 1 gives: a series part `ser A B` of the tree t around the pair x, y -/
structure Blocks (t : SP α) (x y : α) (A B : SP α) : Prop where
  xA : mem A x
  yB : mem B y
  xmax : ∀ z, ¬ lt A x z
  ymin : ∀ z, ¬ lt B z y
  sub  : ∀ z, mem A z ∨ mem B z → mem t z
  size_le : size A + size B ≤ size t
  /-- inside A and B the order of t is the order of `ser A B` -/
  same : ∀ u v, (mem A u ∨ mem B u) → (mem A v ∨ mem B v) → (lt t u v ↔ lt (ser A B) u v)
  /-- every other element has the same relation to all elements of A and B -/
  outside : ∀ z, mem t z → ¬ (mem A z ∨ mem B z) →
    (∀ w, mem A w ∨ mem B w → lt t z w ∧ ¬ lt t w z) ∨
    (∀ w, mem A w ∨ mem B w → lt t w z ∧ ¬ lt t z w) ∨
    (∀ w, mem A w ∨ mem B w → ¬ lt t z w ∧ ¬ lt t w z)

theorem two_blocks : ∀ (t : SP α), ok t → ∀ x y, lt t x y → (∀ z, ¬ (lt t x z ∧ lt t z y)) →
    ∃ A B, Blocks t x y A B
  | leaf _, _, _, _, h, _ => h.elim
  | ser l r, ⟨okl, okr, dis⟩, x, y, h, cov => by
      have notL : ∀ {u}, mem r u → ¬ mem l u := fun h1 h2 => dis _ ⟨h2, h1⟩
      rcases h with ⟨hx, hy⟩ | h | h
      · refine ⟨l, r, hx, hy, ?_, ?_, fun z h => h, Nat.le_refl _, fun u v _ _ => Iff.rfl, ?_⟩
        · intro z hz
          exact cov z ⟨Or.inr (Or.inl hz), Or.inl ⟨(lt_mem l hz).2, hy⟩⟩
        · intro z hz
          exact cov z ⟨Or.inl ⟨hx, (lt_mem r hz).1⟩, Or.inr (Or.inr hz)⟩
        · intro z hz hn; exact (hn hz).elim
      · obtain ⟨A, B, b⟩ := two_blocks l okl x y h
          (fun z hz => cov z ⟨Or.inr (Or.inl hz.1), Or.inr (Or.inl hz.2)⟩)
        have key : ∀ {u v}, mem l u → mem l v → (lt (ser l r) u v ↔ lt l u v) := by
          intro u v hu hv
          constructor
          · rintro (⟨_, h2⟩ | h | h)
            · exact (notL h2 hv).elim
            · exact h
            · exact (notL (lt_mem r h).1 hu).elim
          · exact fun h => Or.inr (Or.inl h)
        refine ⟨A, B, b.xA, b.yB, b.xmax, b.ymin, fun z h => Or.inl (b.sub z h),
          by have := b.size_le; simp only [size]; omega,
          fun u v hu hv => (key (b.sub u hu) (b.sub v hv)).trans (b.same u v hu hv), ?_⟩
        intro z hz hn
        rcases hz with hz | hz
        · rcases b.outside z hz hn with h | h | h
          · exact Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw
          · exact Or.inr (Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
          · exact Or.inr (Or.inr fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
        · refine Or.inr (Or.inl fun w hw => ⟨Or.inl ⟨b.sub w hw, hz⟩, ?_⟩)
          rintro (⟨h1, _⟩ | h | h)
          · exact notL hz h1
          · exact notL hz (lt_mem l h).1
          · exact notL (lt_mem r h).2 (b.sub w hw)
      · obtain ⟨A, B, b⟩ := two_blocks r okr x y h
          (fun z hz => cov z ⟨Or.inr (Or.inr hz.1), Or.inr (Or.inr hz.2)⟩)
        have key : ∀ {u v}, mem r u → mem r v → (lt (ser l r) u v ↔ lt r u v) := by
          intro u v hu hv
          constructor
          · rintro (⟨h1, _⟩ | h | h)
            · exact (notL hu h1).elim
            · exact (notL hu (lt_mem l h).1).elim
            · exact h
          · exact fun h => Or.inr (Or.inr h)
        refine ⟨A, B, b.xA, b.yB, b.xmax, b.ymin, fun z h => Or.inr (b.sub z h),
          by have := b.size_le; simp only [size]; omega,
          fun u v hu hv => (key (b.sub u hu) (b.sub v hv)).trans (b.same u v hu hv), ?_⟩
        intro z hz hn
        rcases hz with hz | hz
        · refine Or.inl fun w hw => ⟨Or.inl ⟨hz, b.sub w hw⟩, ?_⟩
          rintro (⟨h1, _⟩ | h | h)
          · exact notL (b.sub w hw) h1
          · exact notL (b.sub w hw) (lt_mem l h).1
          · exact notL (lt_mem r h).2 hz
        · rcases b.outside z hz hn with h | h | h
          · exact Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw
          · exact Or.inr (Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
          · exact Or.inr (Or.inr fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
  | par l r, ⟨okl, okr, dis⟩, x, y, h, cov => by
      have notL : ∀ {u}, mem r u → ¬ mem l u := fun h1 h2 => dis _ ⟨h2, h1⟩
      rcases h with h | h
      · obtain ⟨A, B, b⟩ := two_blocks l okl x y h (fun z hz => cov z ⟨Or.inl hz.1, Or.inl hz.2⟩)
        have key : ∀ {u v}, mem l u → mem l v → (lt (par l r) u v ↔ lt l u v) := by
          intro u v hu _
          constructor
          · rintro (h | h)
            · exact h
            · exact (notL (lt_mem r h).1 hu).elim
          · exact fun h => Or.inl h
        refine ⟨A, B, b.xA, b.yB, b.xmax, b.ymin, fun z h => Or.inl (b.sub z h),
          by have := b.size_le; simp only [size]; omega,
          fun u v hu hv => (key (b.sub u hu) (b.sub v hv)).trans (b.same u v hu hv), ?_⟩
        intro z hz hn
        rcases hz with hz | hz
        · rcases b.outside z hz hn with h | h | h
          · exact Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw
          · exact Or.inr (Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
          · exact Or.inr (Or.inr fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
        · refine Or.inr (Or.inr fun w hw => ⟨?_, ?_⟩)
          · rintro (h | h)
            · exact notL hz (lt_mem l h).1
            · exact notL (lt_mem r h).2 (b.sub w hw)
          · rintro (h | h)
            · exact notL hz (lt_mem l h).2
            · exact notL (lt_mem r h).1 (b.sub w hw)
      · obtain ⟨A, B, b⟩ := two_blocks r okr x y h (fun z hz => cov z ⟨Or.inr hz.1, Or.inr hz.2⟩)
        have key : ∀ {u v}, mem r u → mem r v → (lt (par l r) u v ↔ lt r u v) := by
          intro u v hu _
          constructor
          · rintro (h | h)
            · exact (notL hu (lt_mem l h).1).elim
            · exact h
          · exact fun h => Or.inr h
        refine ⟨A, B, b.xA, b.yB, b.xmax, b.ymin, fun z h => Or.inr (b.sub z h),
          by have := b.size_le; simp only [size]; omega,
          fun u v hu hv => (key (b.sub u hu) (b.sub v hv)).trans (b.same u v hu hv), ?_⟩
        intro z hz hn
        rcases hz with hz | hz
        · refine Or.inr (Or.inr fun w hw => ⟨?_, ?_⟩)
          · rintro (h | h)
            · exact notL (b.sub w hw) (lt_mem l h).2
            · exact notL (lt_mem r h).1 hz
          · rintro (h | h)
            · exact notL (b.sub w hw) (lt_mem l h).1
            · exact notL (lt_mem r h).2 hz
        · rcases b.outside z hz hn with h | h | h
          · exact Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw
          · exact Or.inr (Or.inl fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)
          · exact Or.inr (Or.inr fun w hw => by
              rw [key hz (b.sub w hw), key (b.sub w hw) hz]; exact h w hw)

/-- in a parallel composition the two blocks are smaller than the whole order (used in the theorem) -/
theorem two_blocks_par (l r : SP α) (h0 : ok (par l r)) (x y : α) (h : lt (par l r) x y)
    (cov : ∀ z, ¬ (lt (par l r) x z ∧ lt (par l r) z y)) :
    ∃ A B, mem A x ∧ mem B y ∧ size A + size B + 1 ≤ size (par l r) := by
  obtain ⟨okl, okr, _⟩ := h0
  have hl := size_pos l
  have hr := size_pos r
  rcases h with h | h
  · obtain ⟨A, B, b⟩ := two_blocks l okl x y h (fun z hz => cov z ⟨Or.inl hz.1, Or.inl hz.2⟩)
    exact ⟨A, B, b.xA, b.yB, by have := b.size_le; simp only [size]; omega⟩
  · obtain ⟨A, B, b⟩ := two_blocks r okr x y h (fun z hz => cov z ⟨Or.inr hz.1, Or.inr hz.2⟩)
    exact ⟨A, B, b.xA, b.yB, by have := b.size_le; simp only [size]; omega⟩

end SP

/-! ## Step 2: comparison of two uniform times -/

/-- Pr[U > z] is (v-z)/(v-c) for U uniform on (c,v), and (v-z)/(v-l) for U uniform on (l,v).  Both are
    multiplied by the positive number (v-c)(v-l).  For z ≤ c the first probability is 1. -/
theorem tail_compare (l c v z : Rat) (h1 : l ≤ c) (h3 : l ≤ z) (h4 : z ≤ v) :
    (c ≤ z → (v - z) * (v - c) ≤ (v - z) * (v - l)) ∧ (z ≤ c → v - z ≤ v - l) := by
  refine ⟨fun _ => Rat.mul_le_mul_of_nonneg_left (by grind) (by grind), fun _ => by grind⟩

/-- f = Pr[Z in A, Z' in B, Z' < Z] = (a/d)(b/d) p with p = Pr[Y' < X].  The result of `cover_bound` gives
    p ≥ 1/(2(d+1)). -/
theorem last_step (a b d p f : Rat) (ha : 0 < a) (hb : 0 < b) (hf : f * (d * d) = a * b * p)
    (h : a * b ≤ 2 * (d + 1) * d * d * f) : 1 ≤ 2 * (d + 1) * p := by
  have pos : 0 < a * b := Rat.mul_pos ha hb
  refine Rat.le_of_mul_le_mul_left (c := a * b) ?_ pos
  have e : a * b * (2 * (d + 1) * p) = 2 * (d + 1) * d * d * f := by grind
  rw [e]; grind

/-! ## Step 3: the main inequality -/

/-- Values of probabilities.  Only these rules are used; the real numbers satisfy them. -/
class Val (K : Type) where
  add : K → K → K
  zero : K
  le : K → K → Prop
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  add_le : ∀ {x y} z, le x y → le (add x z) (add y z)
  cancel : ∀ {x y} z, le (add x z) (add y z) → le x y

section
variable {K : Type} [Val K]
instance : Add K := ⟨Val.add⟩
instance : LE K := ⟨Val.le⟩

theorem v_comm (x y : K) : x + y = y + x := Val.add_comm x y
theorem v_assoc (x y z : K) : x + y + z = x + (y + z) := Val.add_assoc x y z
theorem v_zero (x : K) : x + (Val.zero : K) = x := Val.add_zero x
theorem v_refl (x : K) : x ≤ x := Val.le_refl x
theorem v_trans {x y z : K} (h : x ≤ y) (g : y ≤ z) : x ≤ z := Val.le_trans h g
theorem v_add {x y u v : K} (h : x ≤ y) (g : u ≤ v) : x + u ≤ y + v := by
  have h1 : x + u ≤ y + u := Val.add_le u h
  have h2 : u + y ≤ v + y := Val.add_le y g
  rw [v_comm u y, v_comm v y] at h2
  exact v_trans h1 h2
theorem v_swap (x y u v : K) : (x + y) + (u + v) = (x + u) + (y + v) := by
  rw [v_assoc, v_assoc, ← v_assoc y u v, v_comm y u, v_assoc u y v]

/-- n times x -/
def tm : Nat → K → K
  | 0, _ => Val.zero
  | n + 1, x => tm n x + x

theorem tm_one (x : K) : tm 1 x = x := by
  show Val.zero + x = x
  rw [v_comm, v_zero]
theorem tm_add (m : Nat) (x : K) : ∀ n, tm (m + n) x = tm m x + tm n x
  | 0 => (v_zero _).symm
  | n + 1 => by
      show tm (m + n) x + x = tm m x + (tm n x + x)
      rw [tm_add m x n, v_assoc]
theorem tm_dist (x y : K) : ∀ n, tm n (x + y) = tm n x + tm n y
  | 0 => (v_zero _).symm
  | n + 1 => by
      show tm n (x + y) + (x + y) = (tm n x + x) + (tm n y + y)
      rw [tm_dist x y n, v_swap]
theorem tm_mul (m : Nat) (x : K) : ∀ n, tm (n * m) x = tm n (tm m x)
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
      rw [Nat.succ_mul, tm_add, tm_mul m x n]; rfl
theorem tm_le {x y : K} (h : x ≤ y) : ∀ n, tm n x ≤ tm n y
  | 0 => v_refl _
  | n + 1 => v_add (tm_le h n) h

/-- sum of f over a list -/
def lsum {β : Type} (f : β → K) : List β → K
  | [] => Val.zero
  | b :: L => lsum f L + f b
theorem lsum_const {β : Type} (f : β → K) (c : K) : ∀ L : List β, (∀ b, b ∈ L → f b = c) →
    lsum f L = tm L.length c
  | [], _ => rfl
  | b :: L, h => by
      show lsum f L + f b = tm L.length c + c
      rw [lsum_const f c L (fun b' hb => h b' (List.mem_cons_of_mem _ hb)), h b List.mem_cons_self]
theorem lsum_le {β : Type} (f g : β → K) : ∀ L : List β, (∀ b, b ∈ L → f b ≤ g b) → lsum f L ≤ lsum g L
  | [], _ => v_refl _
  | b :: L, h => v_add (lsum_le f g L (fun b' hb => h b' (List.mem_cons_of_mem _ hb))) (h b List.mem_cons_self)
theorem lsum_tm {β : Type} (f : β → K) (n : Nat) : ∀ L : List β, lsum (fun b => tm n (f b)) L = tm n (lsum f L)
  | [] => by
      show (Val.zero : K) = tm n Val.zero
      induction n with
      | zero => rfl
      | succ n ih => show Val.zero = tm n Val.zero + Val.zero; rw [v_zero]; exact ih
  | b :: L => by
      show lsum (fun b => tm n (f b)) L + tm n (f b) = tm n (lsum f L + f b)
      rw [lsum_tm f n L, tm_dist]
theorem lsum_add {β : Type} (f g : β → K) : ∀ L : List β, lsum (fun b => f b + g b) L = lsum f L + lsum g L
  | [] => (v_zero _).symm
  | b :: L => by
      show lsum (fun b => f b + g b) L + (f b + g b) = (lsum f L + f b) + (lsum g L + g b)
      rw [lsum_add f g L, v_swap]
end

/-- a (finitely additive) probability on a family `Ev` of events -/
structure Prb (Ω K : Type) [Val K] where
  Ev : (Ω → Prop) → Prop
  μ : (Ω → Prop) → K
  ev_not : ∀ {E}, Ev E → Ev (fun w => ¬ E w)
  ev_and : ∀ {E F}, Ev E → Ev F → Ev (fun w => E w ∧ F w)
  ev_true : Ev (fun _ => True)
  nonneg : ∀ {E}, Ev E → Val.zero ≤ μ E
  add : ∀ {E F}, Ev E → Ev F → μ E = μ (fun w => E w ∧ F w) + μ (fun w => E w ∧ ¬ F w)

namespace Prb
variable {Ω K : Type} [Val K] (P : Prb Ω K)

theorem mono {E F : Ω → Prop} (hE : P.Ev E) (hF : P.Ev F) (h : ∀ w, E w → F w) : P.μ E ≤ P.μ F := by
  have h1 := P.add hF hE
  have h2 : (fun w => F w ∧ E w) = E := funext fun w => propext ⟨And.right, fun e => ⟨h w e, e⟩⟩
  rw [h2] at h1
  rw [h1]
  have h3 := v_add (v_refl (P.μ E)) (P.nonneg (P.ev_and hF (P.ev_not hE)))
  rw [v_zero] at h3
  exact h3

/-- an event covered by two events -/
theorem cover {E F G : Ω → Prop} (hE : P.Ev E) (hF : P.Ev F) (hG : P.Ev G)
    (h : ∀ w, E w → F w ∨ G w) : P.μ E ≤ P.μ F + P.μ G := by
  rw [P.add hE hF]
  refine v_add (P.mono (P.ev_and hE hF) hF fun w h => h.2) (P.mono (P.ev_and hE (P.ev_not hF)) hG ?_)
  intro w hw
  rcases h w hw.1 with h | h
  · exact (hw.2 h).elim
  · exact h

open Classical in
/-- number of events of the list that happen at w -/
noncomputable def cnt (E : Nat → Ω → Prop) (w : Ω) : List Nat → Nat
  | [] => 0
  | i :: L => cnt E w L + (if E i w then 1 else 0)

/-- If at least c of the events happen everywhere on B, then the sum of their probabilities
    on B is at least c times the probability of B. -/
theorem count_le (E : Nat → Ω → Prop) (hE : ∀ i, P.Ev (E i)) : ∀ (L : List Nat) (c : Nat) (B : Ω → Prop),
    P.Ev B → (∀ w, B w → c ≤ cnt E w L) → tm c (P.μ B) ≤ lsum (fun i => P.μ (fun w => B w ∧ E i w)) L
  | [], 0, _, _, _ => v_refl _
  | [], c + 1, B, hB, h => by
      -- B is empty here
      have hn : ∀ w, ¬ B w := fun w hw => by have := h w hw; simp [cnt] at this
      have e : (fun w => B w ∧ B w) = B := funext fun w => propext ⟨And.left, fun h => ⟨h, h⟩⟩
      have e' : (fun w => B w ∧ ¬ B w) = B := funext fun w => propext ⟨And.left, fun h => (hn w h).elim⟩
      have h1 := P.add hB hB
      rw [e, e'] at h1
      have h2 : P.μ B ≤ Val.zero := by
        apply Val.cancel (P.μ B)
        show P.μ B + P.μ B ≤ Val.zero + P.μ B
        rw [← h1, v_comm, v_zero]; exact v_refl _
      have h3 : ∀ n, tm n (P.μ B) ≤ (Val.zero : K) := by
        intro n
        induction n with
        | zero => exact v_refl _
        | succ n ih => have := v_add ih h2; rw [v_zero] at this; exact this
      exact h3 _
  | i :: L, 0, B, hB, _ => by
      show Val.zero ≤ lsum _ L + _
      have ih := count_le E hE L 0 B hB (fun _ _ => Nat.zero_le _)
      have h1 := v_add ih (P.nonneg (P.ev_and hB (hE i)))
      rw [v_zero] at h1; exact h1
  | i :: L, c + 1, B, hB, h => by
      have hB1 := P.ev_and hB (hE i)
      have hB2 := P.ev_and hB (P.ev_not (hE i))
      have ih1 := count_le E hE L c _ hB1 (fun w hw => by
        have := h w hw.1; simp only [cnt, if_pos hw.2] at this; omega)
      have ih2 := count_le E hE L (c + 1) _ hB2 (fun w hw => by
        have := h w hw.1; simp only [cnt, if_neg hw.2] at this; omega)
      have split : lsum (fun j => P.μ (fun w => B w ∧ E j w)) L
          = lsum (fun j => P.μ (fun w => (B w ∧ E i w) ∧ E j w)) L
            + lsum (fun j => P.μ (fun w => (B w ∧ ¬ E i w) ∧ E j w)) L := by
        rw [← lsum_add]
        congr 1
        funext j
        rw [P.add (P.ev_and hB (hE j)) (hE i)]
        congr 2
        · funext w; exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
        · funext w; exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      show tm (c + 1) (P.μ B) ≤ lsum (fun j => P.μ (fun w => B w ∧ E j w)) L + P.μ (fun w => B w ∧ E i w)
      rw [split, P.add hB (hE i), tm_dist]
      show (tm c _ + _) + tm (c + 1) _ ≤ _
      have := v_add (v_add ih1 ih2) (v_refl (P.μ (fun w => B w ∧ E i w)))
      rw [v_assoc, v_comm (P.μ (fun w => B w ∧ E i w)), ← v_assoc]
      exact this
end Prb

/-! Ranks among n labelled points. `below v L p` is the number of labels q in L with v q < v p. -/
def below (v : Nat → Nat → Prop) [∀ p q, Decidable (v p q)] (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: L => below v p L + (if v q p then 1 else 0)

section ranks
variable (v : Nat → Nat → Prop) [∀ p q, Decidable (v p q)]

theorem below_le (p : Nat) : ∀ L, below v p L ≤ L.length
  | [] => Nat.le_refl 0
  | q :: L => by have := below_le p L; simp only [below, List.length_cons]; split <;> omega

theorem below_mono (tr : ∀ p q r, v p q → v q r → v p r) {p q : Nat} (h : v p q) : ∀ L, below v p L ≤ below v q L
  | [] => Nat.le_refl 0
  | r :: L => by
      have := below_mono tr h L
      simp only [below]
      by_cases h1 : v r p
      · simp [h1, tr r p q h1 h]; exact this
      · simp [h1]; omega

/-- p itself is counted for q, but not for p -/
theorem below_lt (tr : ∀ p q r, v p q → v q r → v p r) (irr : ∀ p, ¬ v p p) {p q : Nat} (h : v p q) :
    ∀ L, p ∈ L → below v p L + 1 ≤ below v q L
  | r :: L, hp => by
      have hm := below_mono v tr h L
      simp only [below]
      rcases List.mem_cons.1 hp with rfl | hp
      · simp [irr, h]; exact hm
      · have ih := below_lt tr irr h L hp
        by_cases h1 : v r p
        · simp [h1, tr r p q h1 h]; exact ih
        · simp [h1]; omega

theorem below_erase (p q : Nat) (h : v q p) : ∀ L : List Nat, q ∈ L →
    below v p (L.erase q) + 1 = below v p L
  | r :: L, hq => by
      by_cases hr : r = q
      · subst hr; simp [below, h]
      · have hq' : q ∈ L := by
          rcases List.mem_cons.1 hq with e | e
          · exact (hr e.symm).elim
          · exact e
        have ih := below_erase p q h L hq'
        have e : (r :: L).erase q = r :: L.erase q := by
          rw [List.erase_cons]; simp [hr]
        rw [e]; simp only [below]; omega
theorem below_erase_le (p q : Nat) : ∀ L : List Nat, below v p (L.erase q) ≤ below v p L
  | [] => Nat.le_refl 0
  | r :: L => by
      by_cases hr : r = q
      · subst hr; simp [below]
      · have ih := below_erase_le p q L
        have e : (r :: L).erase q = r :: L.erase q := by
          rw [List.erase_cons]; simp [hr]
        rw [e]; simp only [below]; omega

/-- number of labels in L with rank less than k -/
def small (k : Nat) (M : List Nat) : List Nat → Nat
  | [] => 0
  | p :: L => small k M L + (if below v p M < k then 1 else 0)

/-- At least k labels have fewer than k labels below them. -/
theorem small_ge (tot : ∀ p q, v p q ∨ v q p ∨ p = q) (tr : ∀ p q r, v p q → v q r → v p r)
    (irr : ∀ p, ¬ v p p) : ∀ (L : List Nat) (k : Nat), k ≤ L.length → k ≤ small v k L L
  | [], k, h => by
      have h0 : k = 0 := by simpa using h
      subst h0; exact Nat.zero_le _
  | x :: L, k, h => by
      have shift : ∀ (k k' : Nat) (N : List Nat),
          (∀ p, p ∈ N → below v p L < k' → below v p (x :: L) < k) → small v k' L N ≤ small v k (x :: L) N := by
        intro k k' N
        induction N with
        | nil => intro _; exact Nat.le_refl 0
        | cons p N ih =>
            intro hN
            have h1 := ih (fun p hp => hN p (List.mem_cons_of_mem _ hp))
            have h2 := hN p List.mem_cons_self
            simp only [small]
            by_cases hb : below v p L < k'
            · rw [if_pos hb, if_pos (h2 hb)]; omega
            · rw [if_neg hb]; omega
      have hx : below v x (x :: L) = below v x L := by simp [below, irr]
      show k ≤ small v k (x :: L) L + (if below v x (x :: L) < k then 1 else 0)
      rw [hx]
      by_cases hc : below v x L < k
      · rw [if_pos hc]
        have ih := small_ge tot tr irr L (k - 1) (by simp at h; omega)
        have := shift k (k - 1) L (fun p _ hp => by simp only [below]; split <;> omega)
        omega
      · rw [if_neg hc]
        have hl := below_le v x L
        have ih := small_ge tot tr irr L k (by omega)
        have := shift k k L (fun p _ hp => by
          have : ¬ v x p := fun hxp => by have := below_mono v tr hxp L; omega
          simp only [below, if_neg this]; omega)
        omega

/-- If p and q are both among the first a+1 labels, then p is among the first a labels without q. -/
theorem rank_without (tr : ∀ p q r, v p q → v q r → v p r) (irr : ∀ p, ¬ v p p)
    (tot : ∀ p q, v p q ∨ v q p ∨ p = q) (L : List Nat) (p q a : Nat) (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q)
    (h1 : below v p L < a + 1) (h2 : below v q L < a + 1) : below v p (L.erase q) < a := by
  rcases tot p q with h | h | h
  · have := below_lt v tr irr h L hp
    have := below_erase_le v p q L
    omega
  · have := below_erase v p q h L hq; omega
  · exact (hne h).elim
end ranks

open Classical in
/-- The probability facts.  Labels 0,...,d stand for d+1 independent uniform points on one scale:
    label 0 is the random element Z of D in the first copy, label 1 is the random element Z' of D in the
    second copy, labels 2,...,d are the other elements of D in the first copy.
      v w p q     point p is before point q on the common scale
      c1 w p q    time of label q in the interval of copy 2  <  time of label p in the interval of copy 1
      c2 w p q    the same with the two intervals exchanged
      lowA' w     Z' belongs to the first a elements of D in its own (second) copy          -/
structure Model (Ω K : Type) [Val K] (P : Prb Ω K) (a d : Nat) where
  v : Ω → Nat → Nat → Prop
  tr : ∀ w p q r, v w p q → v w q r → v w p r
  irr : ∀ w p, ¬ v w p p
  tot : ∀ w p q, v w p q ∨ v w q p ∨ p = q
  c1 : Ω → Nat → Nat → Prop
  c2 : Ω → Nat → Nat → Prop
  /-- no ties: of two different times one is smaller -/
  noTie : ∀ w p q, c1 w p q ∨ c2 w q p
  lowA' : Ω → Prop
  /-- the events used below are events -/
  ev_low : ∀ p, P.Ev (fun w => below (v w) p (List.range (d + 1)) < a + 1)
  ev_1 : P.Ev (fun w => below (v w) 0 ((List.range (d + 1)).erase 1) < a)
  ev_2 : P.Ev (fun w => below (v w) 1 ((List.range (d + 1)).erase 0) < a ∧ c2 w 1 0)
  ev_c : P.Ev (fun w => c1 w 0 1)
  ev_A' : P.Ev lowA'
  /-- exchangeable points: every pair of labels has the same probability to be among the first a+1 -/
  exch : ∀ p q, p < d + 1 → q < d + 1 → p ≠ q →
    P.μ (fun w => below (v w) p (List.range (d + 1)) < a + 1 ∧ below (v w) q (List.range (d + 1)) < a + 1)
    = P.μ (fun w => below (v w) 0 (List.range (d + 1)) < a + 1 ∧ below (v w) 1 (List.range (d + 1)) < a + 1)
  /-- exchange of the two intervals and of the labels 0 and 1 -/
  swap : P.μ (fun w => below (v w) 1 ((List.range (d + 1)).erase 0) < a ∧ c2 w 1 0)
    = P.μ (fun w => below (v w) 0 ((List.range (d + 1)).erase 1) < a ∧ c1 w 0 1)
  /-- exchange of the two independent copies: if Z and Z' are both in the first block, each one is
      later with the same probability -/
  half : P.μ (fun w => (below (v w) 0 ((List.range (d + 1)).erase 1) < a ∧ lowA' w) ∧ c1 w 0 1)
    = P.μ (fun w => (below (v w) 0 ((List.range (d + 1)).erase 1) < a ∧ lowA' w) ∧ ¬ c1 w 0 1)
  /-- independence of the two copies: Z and Z' are both in the first block with probability (a/d)^2 -/
  indep : tm (d * d) (P.μ (fun w => below (v w) 0 ((List.range (d + 1)).erase 1) < a ∧ lowA' w))
    = tm (a * a) (P.μ (fun _ => True))

section main
open Classical
variable {Ω K : Type} [Val K] {P : Prb Ω K} {a d : Nat}

theorem cnt_eq_small (v : Ω → Nat → Nat → Prop) (k : Nat) (M : List Nat) (w : Ω) : ∀ L,
    Prb.cnt (fun p w => below (v w) p M < k) w L = small (v w) k M L
  | [] => rfl
  | p :: L => by
      simp only [Prb.cnt, small]; rw [cnt_eq_small v k M w L]
      by_cases h : below (v w) p M < k
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]

theorem cnt_erase (E : Nat → Ω → Prop) (w : Ω) (p : Nat) : ∀ L : List Nat, Prb.cnt E w L ≤ Prb.cnt E w (L.erase p) + 1
  | [] => Nat.zero_le _
  | r :: L => by
      by_cases hr : r = p
      · subst hr; simp only [List.erase_cons_head, Prb.cnt]; split <;> omega
      · have ih := cnt_erase E w p L
        have e : (r :: L).erase p = r :: L.erase p := by rw [List.erase_cons]; simp [hr]
        rw [e]; simp only [Prb.cnt]; omega

/-- (d+1) d Pr[labels 0 and 1 are both among the first a+1]  >=  (a+1) a -/
theorem both_first (M : Model Ω K P a d) (had : a ≤ d) :
    tm ((a + 1) * a) (P.μ (fun _ => True)) ≤ tm ((d + 1) * d)
      (P.μ (fun w => below (M.v w) 0 (List.range (d + 1)) < a + 1 ∧ below (M.v w) 1 (List.range (d + 1)) < a + 1)) := by
  let R := List.range (d + 1)
  let E : Nat → Ω → Prop := fun p w => below (M.v w) p R < a + 1
  have hE : ∀ p, P.Ev (E p) := M.ev_low
  have hc : ∀ w, a + 1 ≤ Prb.cnt E w R := fun w => by
    rw [show Prb.cnt E w R = small (M.v w) (a + 1) R R from cnt_eq_small M.v (a + 1) R w R]
    exact small_ge (M.v w) (M.tot w) (M.tr w) (M.irr w) R (a + 1) (by simp [R]; omega)
  -- first count: the labels p
  have h1 := P.count_le E hE R (a + 1) (fun _ => True) P.ev_true (fun w _ => hc w)
  have e1 : (fun i => P.μ (fun w => True ∧ E i w)) = fun i => P.μ (E i) := by
    funext i; congr 1; funext w; exact propext ⟨And.right, fun h => ⟨trivial, h⟩⟩
  rw [e1] at h1
  -- second count: the labels q different from p
  have h2 : ∀ p, p ∈ R → tm a (P.μ (E p)) ≤ tm d (P.μ (fun w => E 0 w ∧ E 1 w)) := by
    intro p hp
    have hp' : p < d + 1 := List.mem_range.1 hp
    have h := P.count_le E hE (R.erase p) a (E p) (hE p) (fun w _ => by
      have := hc w; have := cnt_erase E w p R; omega)
    rw [lsum_const _ (P.μ (fun w => E 0 w ∧ E 1 w)) (R.erase p) (fun q hq => by
      have hq2 := (List.Nodup.mem_erase_iff List.nodup_range).1 hq
      exact M.exch p q hp' (List.mem_range.1 hq2.2) (fun e => hq2.1 e.symm))] at h
    rw [List.length_erase_of_mem hp] at h
    simpa [R] using h
  have h3 := lsum_le _ _ R h2
  rw [lsum_tm, lsum_const _ _ R (fun _ _ => rfl)] at h3
  have h4 := v_trans (tm_le h1 a) h3
  rw [← tm_mul, ← tm_mul] at h4
  have hR : R.length = d + 1 := by simp [R]
  rw [hR] at h4
  rw [Nat.mul_comm (a + 1) a]
  exact h4

/-- The main inequality.  With b = d - a:
    2 (d+1) d^2 Pr[Z in A, Z' in B', Z' before Z]  >=  a b.
    As Pr[Z in A, Z' in B'] = (a/d)(b/d), this says  Pr[Y' < X] >= 1/(2(d+1)). -/
theorem cover_bound (M : Model Ω K P a d) (had : a ≤ d) (hd : 1 ≤ d) :
    tm (a * (d - a)) (P.μ (fun _ => True)) ≤ tm (2 * (d + 1) * d * d)
      (P.μ (fun w => (below (M.v w) 0 ((List.range (d + 1)).erase 1) < a ∧ ¬ M.lowA' w) ∧ M.c1 w 0 1)) := by
  let R := List.range (d + 1)
  let A : Ω → Prop := fun w => below (M.v w) 0 (R.erase 1) < a
  let C : Ω → Prop := fun w => M.c1 w 0 1
  let u := P.μ (fun _ => True)
  let f := P.μ (fun w => (A w ∧ ¬ M.lowA' w) ∧ C w)
  let g := P.μ (fun w => (A w ∧ M.lowA' w) ∧ C w)
  let e := P.μ (fun w => A w ∧ C w)
  have h0 : 0 ∈ R := List.mem_range.2 (by omega)
  have h1 : 1 ∈ R := List.mem_range.2 (by omega)
  -- both labels among the first a+1: one of the two comparisons happens
  have hcov : P.μ (fun w => below (M.v w) 0 R < a + 1 ∧ below (M.v w) 1 R < a + 1) ≤ e + e := by
    have h := P.cover (P.ev_and (M.ev_low 0) (M.ev_low 1)) (P.ev_and M.ev_1 M.ev_c) M.ev_2 (by
      intro w ⟨hw0, hw1⟩
      rcases M.noTie w 0 1 with h | h
      · exact Or.inl ⟨rank_without (M.v w) (M.tr w) (M.irr w) (M.tot w) R 0 1 a h0 h1 (by omega) hw0 hw1, h⟩
      · exact Or.inr ⟨rank_without (M.v w) (M.tr w) (M.irr w) (M.tot w) R 1 0 a h1 h0 (by omega) hw1 hw0, h⟩)
    rw [M.swap] at h
    exact h
  -- split by the block of Z'
  have hef : e = g + f := by
    show P.μ (fun w => A w ∧ C w) = _
    rw [P.add (P.ev_and M.ev_1 M.ev_c) M.ev_A']
    show _ + _ = P.μ _ + P.μ _
    congr 2
    · funext w; exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    · funext w; exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hgg : P.μ (fun w => A w ∧ M.lowA' w) = g + g := by
    rw [P.add (P.ev_and M.ev_1 M.ev_A') M.ev_c]
    show g + _ = g + g
    congr 1
    exact M.half.symm
  have hind : tm (d * d) (g + g) = tm (a * a) u := by rw [← hgg]; exact M.indep
  have hb := v_trans (both_first M had) (tm_le hcov _)
  have hb2 := tm_le hb d
  rw [← tm_mul, ← tm_mul, hef, v_swap, tm_dist] at hb2
  have e1 : tm (d * ((d + 1) * d)) (g + g) = tm ((d + 1) * (a * a)) u := by
    rw [show d * ((d + 1) * d) = (d + 1) * (d * d) by
      rw [Nat.mul_left_comm], tm_mul, hind, ← tm_mul]
  have e2 : d * ((a + 1) * a) = a * (d - a) + (d + 1) * (a * a) := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le had
    subst hb
    rw [Nat.add_sub_cancel_left]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have c1 : a * (a * a) = a * a * a := (Nat.mul_assoc a a a).symm
    have c2 : b * (a * a) = b * a * a := (Nat.mul_assoc b a a).symm
    have c3 : a * b = b * a := Nat.mul_comm a b
    omega
  have e3 : tm (d * ((d + 1) * d)) (f + f) = tm (2 * (d + 1) * d * d) f := by
    rw [tm_dist, ← tm_add]
    congr 1
    have : 2 * (d + 1) * d * d = 2 * (d * ((d + 1) * d)) := by
      rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_comm ((d + 1) * d) d]
    omega
  rw [e1, e2, tm_add, e3] at hb2
  apply Val.cancel (tm ((d + 1) * (a * a)) u)
  rw [v_comm (tm ((d + 1) * (a * a)) u) _] at hb2
  exact hb2
end main

end Cover

#print axioms Cover.SP.two_blocks
#print axioms Cover.SP.two_blocks_par
#print axioms Cover.tail_compare
#print axioms Cover.last_step
#print axioms Cover.cover_bound
