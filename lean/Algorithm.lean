/-
  Algorithm 3.2: machine-checked proofs of Lemma 3.4 and Proposition 4.3.

  Main statements
    Recovery.correct_result        Lemma 3.4: if (E1), (E2) and (E3) hold, every output is P
    Recovery.output_in_inter       Proposition 4.3: every returned dependency is in the intersection order I
    Recovery.output_series_parallel  the returned order is always series-parallel
    Recovery.output_eq_iff         Proposition 4.3: the output is I if and only if I is series-parallel
    Recovery.output_exists         the algorithm always returns an order (finite, nonempty set of tasks)

  How the objects are written
    * A set of tasks is a predicate `B : α → Prop`.
    * One observed sequence is a strict total order `r i`; the sample is the family `r`.
    * `w B x y` is the weight of the pair (x,y) inside the block B, as a whole number.  The paper uses
      N(N-1) binom(2m,m) q̂(x,y).  The proofs hold for every choice of whole-number weights.
    * A series cut is split into two pieces at a time.  Splitting at all cuts at once gives the same result.
    * "Fewest groups" is written as "smallest accepted threshold t", as explained after Algorithm 3.2.
-/
namespace Recovery

variable {α ι : Type}

structure IsOrder (P : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ P x x
  trans : ∀ x y z, P x y → P y z → P x z

/-- one complete sequence, seen as a strict total order -/
structure IsSeq (r : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : ∀ x y z, r x y → r y z → r x z
  total : ∀ x y, x ≠ y → r x y ∨ r y x

/-- the intersection order: x comes before y in every sequence -/
def Inter (r : ι → α → α → Prop) : α → α → Prop := fun x y => ∀ i, r i x y

/-- the order P, restricted to the nonempty set B, is series-parallel -/
inductive SPo (P : α → α → Prop) : (α → Prop) → Prop
  | single (B : α → Prop) (x : α) : (∀ y, B y ↔ y = x) → SPo P B
  | ser (B K : α → Prop) : (∀ x, K x → B x) → (∃ x, K x) → (∃ x, B x ∧ ¬ K x) →
      (∀ x y, K x → B y → ¬ K y → P x y) → SPo P K → SPo P (fun x => B x ∧ ¬ K x) → SPo P B
  | par (B K : α → Prop) : (∀ x, K x → B x) → (∃ x, K x) → (∃ x, B x ∧ ¬ K x) →
      (∀ x y, K x → B y → ¬ K y → ¬ P x y ∧ ¬ P y x) → SPo P K → SPo P (fun x => B x ∧ ¬ K x) → SPo P B

/-- a series cut of the data restricted to B: the tasks of K come first in every sequence -/
structure Cut (r : ι → α → α → Prop) (B K : α → Prop) : Prop where
  sub : ∀ x, K x → B x
  ne : ∃ x, K x
  ne' : ∃ x, B x ∧ ¬ K x
  lt : ∀ x y, K x → B y → ¬ K y → Inter r x y

/-- connected by a path of edges -/
inductive Conn (E : α → α → Prop) : α → α → Prop
  | refl (x : α) : Conn E x x
  | tail {x y z : α} : Conn E x y → E y z → Conn E x z

namespace Conn
variable {E F : α → α → Prop}
theorem trans {x y z : α} (h : Conn E x y) (g : Conn E y z) : Conn E x z := by
  induction g with
  | refl => exact h
  | tail _ e ih => exact tail ih e
theorem symm (hs : ∀ x y, E x y → E y x) {x y : α} (h : Conn E x y) : Conn E y x := by
  induction h with
  | refl => exact refl _
  | tail _ e ih => exact trans (tail (refl _) (hs _ _ e)) ih
theorem mono (h : ∀ x y, E x y → F x y) {x y : α} (g : Conn E x y) : Conn F x y := by
  induction g with
  | refl => exact refl _
  | tail _ e ih => exact tail ih (h _ _ e)
/-- a property that is kept by every edge is kept by every path -/
theorem keep {S : α → Prop} (h : ∀ x y, E x y → S x → S y) {x y : α} (g : Conn E x y) : S x → S y := by
  induction g with
  | refl => exact id
  | tail _ e ih => exact fun hx => h _ _ e (ih hx)
end Conn

/-- comparable tasks of B -/
def Comp (P : α → α → Prop) (B : α → Prop) : α → α → Prop := fun x y => B x ∧ B y ∧ (P x y ∨ P y x)

theorem Comp.symm {P : α → α → Prop} {B : α → Prop} : ∀ x y, Comp P B x y → Comp P B y x :=
  fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩

/-- edges of step 3 with weight at least t -/
def Ed (r : ι → α → α → Prop) (w : (α → Prop) → α → α → Nat) (B : α → Prop) (t : Nat) : α → α → Prop :=
  fun x y => B x ∧ B y ∧ ((Inter r x y ∧ t ≤ w B x y) ∨ (Inter r y x ∧ t ≤ w B y x))

theorem Ed.symm {r : ι → α → α → Prop} {w : (α → Prop) → α → α → Nat} {B : α → Prop} {t : Nat} :
    ∀ x y, Ed r w B t x y → Ed r w B t y x := fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩

/-- the group of x -/
def Grp (E : α → α → Prop) (B : α → Prop) (x : α) : α → Prop := fun y => B y ∧ Conn E x y

/-- the partition for the threshold t is accepted -/
def Accept (r : ι → α → α → Prop) (w : (α → Prop) → α → α → Nat) (B : α → Prop) (t : Nat) : Prop :=
  (∃ x y, B x ∧ B y ∧ ¬ Conn (Ed r w B t) x y) ∧
  ∀ x, B x → (∃ y, Grp (Ed r w B t) B x y ∧ y ≠ x) → ∃ K, Cut r (Grp (Ed r w B t) B x) K

/-- Algorithm 3.2.  `Alg r w B R` says: started on the set B, the algorithm returns the order R. -/
inductive Alg (r : ι → α → α → Prop) (w : (α → Prop) → α → α → Nat) : (α → Prop) → (α → α → Prop) → Prop
  | single (B : α → Prop) (x : α) : (∀ y, B y ↔ y = x) → Alg r w B (fun _ _ => False)
  | ser (B K : α → Prop) (R₁ R₂ : α → α → Prop) : Cut r B K → Alg r w K R₁ → Alg r w (fun x => B x ∧ ¬ K x) R₂ →
      Alg r w B (fun x y => R₁ x y ∨ R₂ x y ∨ (K x ∧ B y ∧ ¬ K y))
  | par (B : α → Prop) (t : Nat) (Rg : (α → Prop) → α → α → Prop) : (∃ x y, B x ∧ B y ∧ x ≠ y) → (∀ K, ¬ Cut r B K) →
      Accept r w B t → (∀ t', Accept r w B t' → t ≤ t') →
      (∀ x, B x → Alg r w (Grp (Ed r w B t) B x) (Rg (Grp (Ed r w B t) B x))) →
      Alg r w B (fun u v => ∃ x, B x ∧ Rg (Grp (Ed r w B t) B x) u v)

/-! ### Series-parallel orders -/

theorem SPo.congr {P : α → α → Prop} {B C : α → Prop} (h : SPo P B) (e : ∀ x, B x ↔ C x) : SPo P C := by
  have : B = C := funext fun x => propext (e x)
  exact this ▸ h

/-- a nonempty subset of a series-parallel order is series-parallel -/
theorem SPo.restrict {P : α → α → Prop} {B : α → Prop} (h : SPo P B) :
    ∀ C : α → Prop, (∀ x, C x → B x) → (∃ x, C x) → SPo P C := by
  induction h with
  | single B x hB =>
      intro C hC ⟨c, hc⟩
      refine .single C x fun y => ⟨fun hy => (hB y).1 (hC y hy), fun hy => ?_⟩
      have : c = x := (hB c).1 (hC c hc)
      rw [hy, ← this]; exact hc
  | ser B K hK _ _ hlt _ _ ih1 ih2 =>
      intro C hC hne
      by_cases h1 : ∃ x, C x ∧ K x
      · by_cases h2 : ∃ x, C x ∧ ¬ K x
        · refine .ser C (fun x => C x ∧ K x) (fun x hx => hx.1) h1 ?_ ?_ (ih1 _ (fun x hx => hx.2) h1) ?_
          · obtain ⟨x, hx, hn⟩ := h2; exact ⟨x, hx, fun h => hn h.2⟩
          · intro x y hx hy hn; exact hlt x y hx.2 (hC y hy) fun h => hn ⟨hy, h⟩
          · refine ih2 _ (fun x hx => ⟨hC x hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩) ?_
            obtain ⟨x, hx, hn⟩ := h2; exact ⟨x, hx, fun h => hn h.2⟩
        · exact ih1 C (fun x hx => Classical.byContradiction fun hn => h2 ⟨x, hx, hn⟩) hne
      · exact ih2 C (fun x hx => ⟨hC x hx, fun hk => h1 ⟨x, hx, hk⟩⟩) hne
  | par B K hK _ _ hlt _ _ ih1 ih2 =>
      intro C hC hne
      by_cases h1 : ∃ x, C x ∧ K x
      · by_cases h2 : ∃ x, C x ∧ ¬ K x
        · refine .par C (fun x => C x ∧ K x) (fun x hx => hx.1) h1 ?_ ?_ (ih1 _ (fun x hx => hx.2) h1) ?_
          · obtain ⟨x, hx, hn⟩ := h2; exact ⟨x, hx, fun h => hn h.2⟩
          · intro x y hx hy hn; exact hlt x y hx.2 (hC y hy) fun h => hn ⟨hy, h⟩
          · refine ih2 _ (fun x hx => ⟨hC x hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩) ?_
            obtain ⟨x, hx, hn⟩ := h2; exact ⟨x, hx, fun h => hn h.2⟩
        · exact ih1 C (fun x hx => Classical.byContradiction fun hn => h2 ⟨x, hx, hn⟩) hne
      · exact ih2 C (fun x hx => ⟨hC x hx, fun hk => h1 ⟨x, hx, hk⟩⟩) hne

/-- a series-parallel set of at least two tasks, in which all tasks are connected by comparable
    pairs, has a true series cut -/
theorem SPo.cut_of_connected {P : α → α → Prop} {B : α → Prop} (h : SPo P B)
    (two : ∃ x y, B x ∧ B y ∧ x ≠ y) (con : ∀ x y, B x → B y → Conn (Comp P B) x y) :
    ∃ K : α → Prop, (∀ x, K x → B x) ∧ (∃ x, K x) ∧ (∃ x, B x ∧ ¬ K x) ∧ (∀ x y, K x → B y → ¬ K y → P x y) := by
  cases h with
  | single _ x hB =>
      obtain ⟨a, b, ha, hb, hab⟩ := two
      exact (hab (((hB a).1 ha).trans ((hB b).1 hb).symm)).elim
  | ser _ K h1 h2 h3 h4 _ _ => exact ⟨K, h1, h2, h3, h4⟩
  | par _ K h1 h2 h3 h4 _ _ =>
      obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb, hnb⟩ := h3
      refine (hnb (Conn.keep (S := K) ?_ (con a b (h1 a ha) hb) ha)).elim
      intro x y e hx
      refine Classical.byContradiction fun hy => ?_
      have := h4 x y hx e.2.1 hy
      exact e.2.2.elim this.1 this.2

/-! ### The groups -/

theorem grp_conn {P : α → α → Prop} {B : α → Prop} {x y : α} (h : Conn (Comp P B) x y) :
    Conn (Comp P (Grp (Comp P B) B x)) x y := by
  induction h with
  | refl => exact .refl _
  | tail p e ih => exact .tail ih ⟨⟨e.1, p⟩, ⟨e.2.1, .tail p e⟩, e.2.2⟩

/-- each part with more than one task of a series-parallel order has a true series cut -/
theorem part_cut {P : α → α → Prop} {B : α → Prop} (h : SPo P B) {x : α} (hx : B x)
    (two : ∃ y, Grp (Comp P B) B x y ∧ y ≠ x) :
    ∃ K : α → Prop, (∀ y, K y → Grp (Comp P B) B x y) ∧ (∃ y, K y) ∧ (∃ y, Grp (Comp P B) B x y ∧ ¬ K y) ∧
      (∀ y z, K y → Grp (Comp P B) B x z → ¬ K z → P y z) := by
  refine (h.restrict _ (fun y hy => hy.1) ⟨x, hx, .refl _⟩).cut_of_connected ?_ ?_
  · obtain ⟨y, hy, hne⟩ := two; exact ⟨y, x, hy, ⟨hx, .refl _⟩, hne⟩
  · intro a b ha hb
    exact ((grp_conn ha.2).symm Comp.symm).trans (grp_conn hb.2)

/-! ### Proposition 4.3 -/

variable {r : ι → α → α → Prop} {w : (α → Prop) → α → α → Nat}

/-- every returned dependency is in the intersection order -/
theorem output_in_inter {B : α → Prop} {R : α → α → Prop} (h : Alg r w B R) :
    ∀ u v, R u v → B u ∧ B v ∧ Inter r u v := by
  induction h with
  | single B x _ => intro u v h; exact h.elim
  | ser B K R₁ R₂ c _ _ ih1 ih2 =>
      intro u v h
      rcases h with h | h | h
      · have := ih1 u v h; exact ⟨c.sub u this.1, c.sub v this.2.1, this.2.2⟩
      · have := ih2 u v h; exact ⟨this.1.1, this.2.1.1, this.2.2⟩
      · exact ⟨c.sub u h.1, h.2.1, c.lt u v h.1 h.2.1 h.2.2⟩
  | par B t Rg _ _ _ _ _ ih =>
      intro u v ⟨x, hx, h⟩
      have := ih x hx u v h; exact ⟨this.1.1, this.2.1.1, this.2.2⟩

theorem inter_asymm (hi : Nonempty ι) (hr : ∀ i, IsSeq (r i)) {x y : α} (h : Inter r x y) : ¬ Inter r y x := by
  obtain ⟨i⟩ := hi
  exact fun g => (hr i).irrefl x ((hr i).trans _ _ _ (h i) (g i))

/-- if the intersection order is series-parallel, the algorithm returns it -/
theorem output_eq_inter (hi : Nonempty ι) (hr : ∀ i, IsSeq (r i)) {B : α → Prop} {R : α → α → Prop}
    (h : Alg r w B R) : SPo (Inter r) B → ∀ u v, R u v ↔ (B u ∧ B v ∧ Inter r u v) := by
  induction h with
  | single B x hB =>
      intro _ u v
      refine ⟨fun h => h.elim, fun ⟨hu, hv, h⟩ => ?_⟩
      rw [(hB u).1 hu, (hB v).1 hv] at h
      exact inter_asymm hi hr h h
  | ser B K R₁ R₂ c a1 a2 ih1 ih2 =>
      intro sp u v
      have i1 := ih1 (sp.restrict K c.sub c.ne) u v
      have i2 := ih2 (sp.restrict _ (fun x hx => hx.1) c.ne') u v
      constructor
      · exact output_in_inter (.ser B K R₁ R₂ c a1 a2) u v
      · intro ⟨hu, hv, h⟩
        by_cases ku : K u
        · by_cases kv : K v
          · exact Or.inl (i1.2 ⟨ku, kv, h⟩)
          · exact Or.inr (Or.inr ⟨ku, hv, kv⟩)
        · by_cases kv : K v
          · exact (inter_asymm hi hr h (c.lt v u kv hu ku)).elim
          · exact Or.inr (Or.inl (i2.2 ⟨⟨hu, ku⟩, ⟨hv, kv⟩, h⟩))
  | par B t Rg two nocut acc least a ih =>
      intro sp u v
      -- with all edges (threshold 0) the groups are the parts of the intersection order
      have e0 : Ed r w B 0 = Comp (Inter r) B := by
        funext x y; refine propext ⟨fun h => ⟨h.1, h.2.1, h.2.2.imp And.left And.left⟩, fun h => ⟨h.1, h.2.1, h.2.2.imp (⟨·, Nat.zero_le _⟩) (⟨·, Nat.zero_le _⟩)⟩⟩
      have acc0 : Accept r w B 0 := by
        constructor
        · refine Classical.byContradiction fun hn => ?_
          obtain ⟨K, k1, k2, k3, k4⟩ := sp.cut_of_connected two (fun x y hx hy => Classical.byContradiction fun hc =>
            hn ⟨x, y, hx, hy, by rw [e0]; exact hc⟩)
          exact nocut K ⟨k1, k2, k3, k4⟩
        · intro x hx h2
          rw [e0] at h2 ⊢
          obtain ⟨K, k1, k2, k3, k4⟩ := part_cut sp hx h2
          exact ⟨K, k1, k2, k3, k4⟩
      have ht : t = 0 := Nat.le_zero.1 (least 0 acc0)
      constructor
      · exact output_in_inter (.par B t Rg two nocut acc least a) u v
      · intro ⟨hu, hv, h⟩
        refine ⟨u, hu, (ih u hu (sp.restrict _ (fun y hy => hy.1) ⟨u, hu, .refl _⟩) u v).2 ⟨⟨hu, .refl _⟩, ⟨hv, ?_⟩, h⟩⟩
        exact .tail (.refl _) ⟨hu, hv, Or.inl ⟨h, by omega⟩⟩

/-! The returned order is series-parallel. -/

theorem SPo.of_eq {P Q : α → α → Prop} {B : α → Prop} (h : SPo P B)
    (e : ∀ x y, B x → B y → (P x y ↔ Q x y)) : SPo Q B := by
  induction h with
  | single B x hB => exact .single B x hB
  | ser B K h1 h2 h3 h4 _ _ ih1 ih2 =>
      exact .ser B K h1 h2 h3 (fun x y hx hy hn => (e x y (h1 x hx) hy).1 (h4 x y hx hy hn))
        (ih1 fun x y hx hy => e x y (h1 x hx) (h1 y hy)) (ih2 fun x y hx hy => e x y hx.1 hy.1)
  | par B K h1 h2 h3 h4 _ _ ih1 ih2 =>
      refine .par B K h1 h2 h3 (fun x y hx hy hn => ?_)
        (ih1 fun x y hx hy => e x y (h1 x hx) (h1 y hy)) (ih2 fun x y hx hy => e x y hx.1 hy.1)
      have := h4 x y hx hy hn
      exact ⟨fun h => this.1 ((e x y (h1 x hx) hy).2 h), fun h => this.2 ((e y x hy (h1 x hx)).2 h)⟩

/-- finitely many series-parallel groups without relations between them form a series-parallel order -/
theorem SPo.union {P : α → α → Prop} {G : α → α → Prop} (gs : ∀ x y, G x y → G y x)
    (gt : ∀ x y z, G x y → G y z → G x z) (gr : ∀ x, G x x) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → ∀ B : α → Prop, (∀ x, B x → x ∈ l) → (∃ x, B x) →
      (∀ x y, B x → B y → ¬ G x y → ¬ P x y ∧ ¬ P y x) → (∀ x, B x → SPo P (fun y => B y ∧ G x y)) → SPo P B
  | 0, l, hl, B, hB, ⟨x, hx⟩, _, _ => by
      have h1 := hB x hx
      have h2 : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
      rw [h2] at h1; exact (List.not_mem_nil h1).elim
  | n + 1, l, hl, B, hB, ⟨x, hx⟩, hP, hS => by
      by_cases h : ∃ y, B y ∧ ¬ G x y
      · obtain ⟨z, hz, hzn⟩ := h
        refine .par B (fun y => B y ∧ G x y) (fun y hy => hy.1) ⟨x, hx, gr x⟩ ⟨z, hz, fun h => hzn h.2⟩ ?_ (hS x hx) ?_
        · intro a b ha hb hn
          exact hP a b ha.1 hb fun g => hn ⟨hb, gt _ _ _ ha.2 g⟩
        · classical
          have hlen : (l.filter (fun y => decide (¬ G x y))).length ≤ n := by
            have h1 : x ∈ l := hB x hx
            have : (l.filter (fun y => decide (¬ G x y))).length < l.length := by
              rw [← Nat.not_le]
              intro hge
              have h2 := List.length_filter_eq_length_iff.1 (Nat.le_antisymm (List.length_filter_le _ _) hge) x h1
              exact (of_decide_eq_true h2) (gr x)
            omega
          refine SPo.union gs gt gr n _ hlen _ ?_ ⟨z, hz, fun h => hzn h.2⟩ ?_ ?_
          · intro y hy
            exact List.mem_filter.2 ⟨hB y hy.1, decide_eq_true fun g => hy.2 ⟨hy.1, g⟩⟩
          · intro a b ha hb; exact hP a b ha.1 hb.1
          · intro a ha
            refine (hS a ha.1).congr fun y => ⟨fun hy => ⟨⟨hy.1, fun g => ha.2 ⟨ha.1, gt _ _ _ g.2 (gs _ _ hy.2)⟩⟩, hy.2⟩,
              fun hy => ⟨hy.1.1, hy.2⟩⟩
      · exact (hS x hx).congr fun y => ⟨And.left, fun hy => ⟨hy, Classical.byContradiction fun g => h ⟨y, hy, g⟩⟩⟩

/-- two tasks of the same group name the same group -/
theorem grp_eq {B : α → Prop} {t : Nat} {x y : α} (h : Conn (Ed r w B t) x y) :
    Grp (Ed r w B t) B y = Grp (Ed r w B t) B x :=
  funext fun _ => propext ⟨fun g => ⟨g.1, h.trans g.2⟩, fun g => ⟨g.1, (h.symm Ed.symm).trans g.2⟩⟩

/-- the returned order is always series-parallel -/
theorem output_series_parallel (l : List α) {B : α → Prop} {R : α → α → Prop}
    (h : Alg r w B R) : (∀ x, B x → x ∈ l) → SPo R B := by
  induction h with
  | single B x hB => exact fun _ => .single B x hB
  | ser B K R₁ R₂ c a1 a2 ih1 ih2 =>
      intro hl
      have k1 := output_in_inter a1
      have k2 := output_in_inter a2
      refine .ser B K c.sub c.ne c.ne' (fun x y hx hy hn => Or.inr (Or.inr ⟨hx, hy, hn⟩))
        ((ih1 fun x hx => hl x (c.sub x hx)).of_eq ?_) ((ih2 fun x hx => hl x hx.1).of_eq ?_)
      · intro x y hx hy
        refine ⟨Or.inl, fun h => ?_⟩
        rcases h with h | h | h
        · exact h
        · exact ((k2 x y h).1.2 hx).elim
        · exact (h.2.2 hy).elim
      · intro x y hx hy
        refine ⟨fun h => Or.inr (Or.inl h), fun h => ?_⟩
        rcases h with h | h | h
        · exact (hx.2 (k1 x y h).1).elim
        · exact h
        · exact (hx.2 h.1).elim
  | par B t Rg two _ _ _ a ih =>
      intro hl
      have k := fun x hx => output_in_inter (a x hx)
      -- the relation inside a group does not depend on the task that names the group
      refine SPo.union (G := Conn (Ed r w B t)) (fun x y h => h.symm Ed.symm) (fun x y z h g => h.trans g) (fun x => .refl x)
        l.length l (Nat.le_refl _) B hl (by obtain ⟨x, _, hx, _⟩ := two; exact ⟨x, hx⟩) ?_ ?_
      · intro x y hx hy hn
        constructor
        · rintro ⟨z, hz, h⟩
          have := k z hz x y h
          exact hn ((this.1.2.symm Ed.symm).trans this.2.1.2)
        · rintro ⟨z, hz, h⟩
          have := k z hz y x h
          exact hn ((this.2.1.2.symm Ed.symm).trans this.1.2)
      · intro x hx
        refine (ih x hx fun y hy => hl y hy.1).of_eq fun a b ha hb => ⟨fun h => ⟨x, hx, h⟩, fun ⟨z, hz, h⟩ => ?_⟩
        have hza := (k z hz a b h).1.2
        rw [← grp_eq hza, grp_eq ha.2] at h
        exact h

/-- Proposition 4.3.  Every returned dependency is in I (`output_in_inter`), and the output is I
    exactly when I is series-parallel. -/
theorem output_eq_iff (hi : Nonempty ι) (hr : ∀ i, IsSeq (r i)) (l : List α) {B : α → Prop} {R : α → α → Prop}
    (hl : ∀ x, B x → x ∈ l) (h : Alg r w B R) :
    (∀ u v, R u v ↔ (B u ∧ B v ∧ Inter r u v)) ↔ SPo (Inter r) B := by
  refine ⟨fun e => (output_series_parallel l h hl).of_eq fun x y hx hy => ?_, output_eq_inter hi hr h⟩
  exact (e x y).trans ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩

/-! ### Lemma 3.4 -/

/-- the sets that the true decomposition of P reaches, starting from the set A of all tasks:
    split at a true series cut, or go to one part of a parallel composition -/
inductive Block (P : α → α → Prop) (A : α → Prop) : (α → Prop) → Prop
  | all : Block P A A
  | left (B K : α → Prop) : Block P A B → (∀ x, K x → B x) → (∃ x, K x) → (∃ x, B x ∧ ¬ K x) →
      (∀ x y, K x → B y → ¬ K y → P x y) → Block P A K
  | right (B K : α → Prop) : Block P A B → (∀ x, K x → B x) → (∃ x, K x) → (∃ x, B x ∧ ¬ K x) →
      (∀ x y, K x → B y → ¬ K y → P x y) → Block P A (fun x => B x ∧ ¬ K x)
  | part (B : α → Prop) (x : α) : Block P A B → B x → Block P A (Grp (Comp P B) B x)

/-- a parallel block: a reached set with at least two parts -/
def ParBlock (P : α → α → Prop) (A B : α → Prop) : Prop :=
  Block P A B ∧ ∃ x y, B x ∧ B y ∧ ¬ Conn (Comp P B) x y

/-- (E1) the union of any two parts of B has no series cut -/
def E1 (P : α → α → Prop) (r : ι → α → α → Prop) (B : α → Prop) : Prop :=
  ∀ x y, B x → B y → ¬ Conn (Comp P B) x y →
    ∀ K, ¬ Cut r (fun z => Grp (Comp P B) B x z ∨ Grp (Comp P B) B y z) K

/-- (E2) for different parts, a pair with a fixed order in the sample has a weight below t₀ -/
def E2 (P : α → α → Prop) (r : ι → α → α → Prop) (w : (α → Prop) → α → α → Nat) (t₀ : Nat) (B : α → Prop) : Prop :=
  ∀ x y, B x → B y → ¬ Conn (Comp P B) x y → Inter r x y → w B x y < t₀

/-- (E3) the edges of weight at least t₀ connect every part of B -/
def E3 (P : α → α → Prop) (r : ι → α → α → Prop) (w : (α → Prop) → α → α → Nat) (t₀ : Nat) (B : α → Prop) : Prop :=
  ∀ x y, B x → B y → Conn (Comp P B) x y →
    Conn (fun a b => Grp (Comp P B) B x a ∧ Grp (Comp P B) B x b ∧ Ed r w B t₀ a b) x y

/-- (E1) implies: a union of two or more parts has no series cut -/
theorem no_cut {P : α → α → Prop} {B : α → Prop} (e1 : E1 P r B) (S : α → Prop) (hS : ∀ x, S x → B x)
    (closed : ∀ x y, S x → Conn (Comp P B) x y → B y → S y)
    (two : ∃ x y, S x ∧ S y ∧ ¬ Conn (Comp P B) x y) (K : α → Prop) : ¬ Cut r S K := by
  intro c
  -- some task of K and some task outside K lie in different parts
  have key : ∃ k l, K k ∧ S l ∧ ¬ K l ∧ ¬ Conn (Comp P B) k l := by
    obtain ⟨k, hk⟩ := c.ne
    obtain ⟨l, hl, hnl⟩ := c.ne'
    by_cases h : Conn (Comp P B) k l
    · obtain ⟨x, y, hx, hy, hxy⟩ := two
      have : ∃ m, S m ∧ ¬ Conn (Comp P B) k m := by
        by_cases g : Conn (Comp P B) k x
        · exact ⟨y, hy, fun g' => hxy ((g.symm Comp.symm).trans g')⟩
        · exact ⟨x, hx, g⟩
      obtain ⟨m, hm, hkm⟩ := this
      by_cases km : K m
      · exact ⟨m, l, km, hl, hnl, fun g => hkm (h.trans (g.symm Comp.symm))⟩
      · exact ⟨k, m, hk, hm, km, hkm⟩
    · exact ⟨k, l, hk, hl, hnl, h⟩
  obtain ⟨k, l, hk, hl, hnl, hkl⟩ := key
  have bk := hS k (c.sub k hk)
  have bl := hS l hl
  have sub : ∀ z, (Grp (Comp P B) B k z ∨ Grp (Comp P B) B l z) → S z := by
    intro z hz
    rcases hz with hz | hz
    · exact closed k z (c.sub k hk) hz.2 hz.1
    · exact closed l z hl hz.2 hz.1
  refine e1 k l bk bl hkl (fun z => K z ∧ (Grp (Comp P B) B k z ∨ Grp (Comp P B) B l z)) ⟨fun z hz => hz.2, ⟨k, hk, Or.inl ⟨bk, .refl _⟩⟩,
    ⟨l, Or.inr ⟨bl, .refl _⟩, fun h => hnl h.1⟩, fun x y hx hy hn => c.lt x y hx.1 (sub y hy) fun h => hn ⟨h, hy⟩⟩

/-- under (E1), every series cut of the data is a true series cut -/
theorem data_cut_true {P : α → α → Prop} {A : α → Prop} (hi : Nonempty ι) (hr : ∀ i, IsSeq (r i))
    (hP : ∀ x y, P x y → Inter r x y) (e1 : ∀ B, ParBlock P A B → E1 P r B) {B : α → Prop} (sp : SPo P B) :
    Block P A B → ∀ K, Cut r B K → ∀ k l, K k → B l → ¬ K l → P k l := by
  -- a disconnected block has no cut at all
  have dis : ∀ B, Block P A B → (∃ x y, B x ∧ B y ∧ ¬ Conn (Comp P B) x y) → ∀ K, ¬ Cut r B K :=
    fun B b two K => no_cut (e1 B ⟨b, two⟩) B (fun _ h => h) (fun _ _ _ _ h => h) two K
  induction sp with
  | single B x hB =>
      intro _ K c k l hk hl hn
      have h1 := (hB k).1 (c.sub k hk)
      have h2 := (hB l).1 hl
      rw [h1] at hk; rw [h2] at hn; exact (hn hk).elim
  | ser B J h1 h2 h3 h4 _ _ ih1 ih2 =>
      intro b K c k l hk hl hn
      have bk := c.sub k hk
      by_cases jk : J k
      · by_cases jl : J l
        · exact ih1 (.left B J b h1 h2 h3 h4) (fun x => K x ∧ J x) ⟨fun x hx => hx.2, ⟨k, hk, jk⟩, ⟨l, jl, fun h => hn h.1⟩,
            fun x y hx hy hxy => c.lt x y hx.1 (h1 y hy) fun h => hxy ⟨h, hy⟩⟩ k l ⟨hk, jk⟩ jl fun h => hn h.1
        · exact h4 k l jk hl jl
      · by_cases jl : J l
        · exact (inter_asymm hi hr (hP _ _ (h4 l k jl bk jk)) (c.lt k l hk hl hn)).elim
        · exact ih2 (.right B J b h1 h2 h3 h4) (fun x => K x ∧ ¬ J x) ⟨fun x hx => ⟨c.sub x hx.1, hx.2⟩, ⟨k, hk, jk⟩, ⟨l, ⟨hl, jl⟩, fun h => hn h.1⟩,
            fun x y hx hy hxy => c.lt x y hx.1 hy.1 fun h => hxy ⟨h, hy.2⟩⟩ k l ⟨hk, jk⟩ ⟨hl, jl⟩ fun h => hn h.1
  | par B J h1 h2 h3 h4 _ _ _ _ =>
      intro b K c
      obtain ⟨x, hx⟩ := h2
      obtain ⟨y, hy, hny⟩ := h3
      refine (dis B b ⟨x, y, h1 x hx, hy, fun g => hny (Conn.keep (S := J) ?_ g hx)⟩ K c).elim
      intro a d e ha
      refine Classical.byContradiction fun hd => ?_
      have := h4 a d ha e.2.1 hd
      exact e.2.2.elim this.1 this.2

/-- **Lemma 3.4.**  P is series-parallel, the sequences are valid for P, and the three events hold for all
    parallel blocks.  Then the algorithm, started on a true block, returns exactly P on this block. -/
theorem correct_on_block {P : α → α → Prop} {A : α → Prop} (hi : Nonempty ι) (hr : ∀ i, IsSeq (r i))
    (oP : IsOrder P) (hP : ∀ x y, P x y → Inter r x y) (t₀ : (α → Prop) → Nat)
    (e1 : ∀ B, ParBlock P A B → E1 P r B) (e2 : ∀ B, ParBlock P A B → E2 P r w (t₀ B) B)
    (e3 : ∀ B, ParBlock P A B → E3 P r w (t₀ B) B) {B : α → Prop} {R : α → α → Prop} (h : Alg r w B R) :
    Block P A B → SPo P B → ∀ u v, R u v ↔ (B u ∧ B v ∧ P u v) := by
  induction h with
  | single B x hB =>
      intro _ _ u v
      refine ⟨fun h => h.elim, fun ⟨hu, hv, h⟩ => ?_⟩
      rw [(hB u).1 hu, (hB v).1 hv] at h
      exact oP.irrefl _ h
  | ser B K R₁ R₂ c _ _ ih1 ih2 =>
      intro b sp u v
      have tr := data_cut_true hi hr hP e1 sp b K c
      have i1 := ih1 (.left B K b c.sub c.ne c.ne' tr) (sp.restrict K c.sub c.ne) u v
      have i2 := ih2 (.right B K b c.sub c.ne c.ne' tr) (sp.restrict _ (fun x hx => hx.1) c.ne') u v
      constructor
      · intro h
        rcases h with h | h | h
        · have := i1.1 h; exact ⟨c.sub u this.1, c.sub v this.2.1, this.2.2⟩
        · have := i2.1 h; exact ⟨this.1.1, this.2.1.1, this.2.2⟩
        · exact ⟨c.sub u h.1, h.2.1, tr u v h.1 h.2.1 h.2.2⟩
      · intro ⟨hu, hv, h⟩
        by_cases ku : K u
        · by_cases kv : K v
          · exact Or.inl (i1.2 ⟨ku, kv, h⟩)
          · exact Or.inr (Or.inr ⟨ku, hv, kv⟩)
        · by_cases kv : K v
          · exact (oP.irrefl u (oP.trans _ _ _ h (tr v u kv hu ku))).elim
          · exact Or.inr (Or.inl (i2.2 ⟨⟨hu, ku⟩, ⟨hv, kv⟩, h⟩))
  | par B t Rg two nocut acc least _ ih =>
      intro b sp u v
      -- B is a parallel block: a connected block would have a true cut
      have pb : ParBlock P A B := by
        refine ⟨b, Classical.byContradiction fun hn => ?_⟩
        obtain ⟨K, k1, k2, k3, k4⟩ := sp.cut_of_connected two (fun x y hx hy => Classical.byContradiction fun hc => hn ⟨x, y, hx, hy, hc⟩)
        exact nocut K ⟨k1, k2, k3, fun x y hx hy hn => hP _ _ (k4 x y hx hy hn)⟩
      -- at t₀ the groups are the true parts
      have g0 : ∀ x y, B x → (Conn (Ed r w B (t₀ B)) x y ↔ Conn (Comp P B) x y) := by
        intro x y hx
        constructor
        · intro g
          have : ∀ a d, Ed r w B (t₀ B) a d → Conn (Comp P B) a d := by
            intro a d ⟨ha, hd, e⟩
            refine Classical.byContradiction fun hn => ?_
            rcases e with e | e
            · exact absurd (e2 B pb a d ha hd hn e.1) (Nat.not_lt.2 e.2)
            · exact absurd (e2 B pb d a hd ha (fun g => hn (g.symm Comp.symm)) e.1) (Nat.not_lt.2 e.2)
          induction g with
          | refl => exact .refl _
          | tail _ e ih => exact ih.trans (this _ _ e)
        · intro g
          have hy : B y := by
            cases g with
            | refl => exact hx
            | tail _ e => exact e.2.1
          exact (e3 B pb x y hx hy g).mono fun a d e => e.2.2
      have acc0 : Accept r w B (t₀ B) := by
        constructor
        · obtain ⟨x, y, hx, hy, hn⟩ := pb.2
          exact ⟨x, y, hx, hy, fun g => hn ((g0 x y hx).1 g)⟩
        · intro x hx h2
          have e : Grp (Ed r w B (t₀ B)) B x = Grp (Comp P B) B x :=
            funext fun y => propext (and_congr_right fun _ => g0 x y hx)
          rw [e] at h2 ⊢
          obtain ⟨K, k1, k2, k3, k4⟩ := part_cut sp hx h2
          exact ⟨K, k1, k2, k3, fun y z hy hz hn => hP _ _ (k4 y z hy hz hn)⟩
      have ht : t ≤ t₀ B := least _ acc0
      -- so every chosen group is a union of true parts; two parts are impossible
      have g1 : ∀ x y, B x → Conn (Comp P B) x y → Conn (Ed r w B t) x y := by
        intro x y hx g
        refine ((g0 x y hx).2 g).mono fun a d e => ⟨e.1, e.2.1, ?_⟩
        exact e.2.2.imp (fun h => ⟨h.1, Nat.le_trans ht h.2⟩) (fun h => ⟨h.1, Nat.le_trans ht h.2⟩)
      have g2 : ∀ x y, B x → B y → Conn (Ed r w B t) x y → Conn (Comp P B) x y := by
        intro x y hx hy g
        refine Classical.byContradiction fun hn => ?_
        obtain ⟨K, hK⟩ := acc.2 x hx ⟨y, ⟨hy, g⟩, fun e => hn (e ▸ .refl _)⟩
        exact no_cut (e1 B pb) (Grp (Ed r w B t) B x) (fun z hz => hz.1)
          (fun a d ha g' hd => ⟨hd, ha.2.trans (g1 a d ha.1 g')⟩) ⟨x, y, ⟨hx, .refl _⟩, ⟨hy, g⟩, hn⟩ K hK
      have ge : ∀ x, B x → Grp (Ed r w B t) B x = Grp (Comp P B) B x := fun x hx =>
        funext fun y => propext ⟨fun h => ⟨h.1, g2 x y hx h.1 h.2⟩, fun h => ⟨h.1, g1 x y hx h.2⟩⟩
      have ih' : ∀ x, B x → ∀ u v, Rg (Grp (Ed r w B t) B x) u v ↔ (Grp (Ed r w B t) B x u ∧ Grp (Ed r w B t) B x v ∧ P u v) := by
        intro x hx
        refine ih x hx ?_ (sp.restrict _ (fun y hy => hy.1) ⟨x, hx, .refl _⟩)
        rw [ge x hx]; exact .part B x b hx
      constructor
      · intro ⟨x, hx, h⟩
        have := (ih' x hx u v).1 h
        exact ⟨this.1.1, this.2.1.1, this.2.2⟩
      · intro ⟨hu, hv, h⟩
        exact ⟨u, hu, (ih' u hu u v).2 ⟨⟨hu, .refl _⟩, ⟨hv, g1 u v hu (.tail (.refl _) ⟨hu, hv, Or.inl h⟩)⟩, h⟩⟩

/-- **Lemma 3.4** for the full set A of tasks -/
theorem correct_result {P : α → α → Prop} {A : α → Prop} (hi : Nonempty ι) (hr : ∀ i, IsSeq (r i))
    (oP : IsOrder P) (sp : SPo P A) (hP : ∀ x y, P x y → ∀ i, r i x y) (t₀ : (α → Prop) → Nat)
    (e1 : ∀ B, ParBlock P A B → E1 P r B) (e2 : ∀ B, ParBlock P A B → E2 P r w (t₀ B) B)
    (e3 : ∀ B, ParBlock P A B → E3 P r w (t₀ B) B) {R : α → α → Prop} (h : Alg r w A R) :
    ∀ u v, R u v ↔ (A u ∧ A v ∧ P u v) :=
  correct_on_block hi hr oP hP t₀ e1 e2 e3 h .all sp

/-! ### The algorithm always returns an order -/

/-- a nonempty set of natural numbers has a smallest element -/
theorem least (S : Nat → Prop) : ∀ n, S n → ∃ t, S t ∧ ∀ t', S t' → t ≤ t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ m, m < n ∧ S m
    · obtain ⟨m, hm, hs⟩ := h; exact ih m hm hs
    · exact ⟨n, hn, fun t' ht => Nat.not_lt.1 fun hl => h ⟨t', hl, ht⟩⟩

/-- finitely many weights have an upper bound -/
theorem bounded (f : α → α → Nat) (l : List α) : ∃ M, ∀ x y, x ∈ l → y ∈ l → f x y < M := by
  have one : ∀ (g : α → Nat) (l : List α), ∃ M, ∀ x, x ∈ l → g x < M := by
    intro g l
    induction l with
    | nil => exact ⟨0, fun x hx => (List.not_mem_nil hx).elim⟩
    | cons a l ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨M + g a + 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hM x hx; omega
  have h1 : ∀ x, ∃ M, ∀ y, y ∈ l → f x y < M := fun x => one (f x) l
  obtain ⟨M, hM⟩ := one (fun x => Classical.choose (h1 x)) l
  exact ⟨M, fun x y hx hy => Nat.lt_trans (Classical.choose_spec (h1 x) y hy) (hM x hx)⟩

/-- on a nonempty finite set of tasks, the algorithm returns an order -/
theorem output_exists (r : ι → α → α → Prop) (w : (α → Prop) → α → α → Nat) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → ∀ B : α → Prop, (∀ x, B x ↔ x ∈ l) → (∃ x, B x) → ∃ R, Alg r w B R := by
  classical
  -- a proper subset has a shorter list
  have shorter : ∀ (n : Nat) (l : List α), l.length ≤ n + 1 → ∀ (B C : α → Prop), (∀ x, B x ↔ x ∈ l) → (∀ x, C x → B x) →
      (∃ x, B x ∧ ¬ C x) → ∃ l' : List α, l'.length ≤ n ∧ ∀ x, C x ↔ x ∈ l' := by
    intro n l hl B C hB hC ⟨z, hz, hnz⟩
    refine ⟨l.filter (fun x => decide (C x)), ?_, fun x => ?_⟩
    · have : (l.filter (fun x => decide (C x))).length < l.length := by
        rw [← Nat.not_le]
        intro hge
        have h2 := List.length_filter_eq_length_iff.1 (Nat.le_antisymm (List.length_filter_le _ _) hge) z ((hB z).1 hz)
        exact hnz (of_decide_eq_true h2)
      omega
    · rw [List.mem_filter]
      exact ⟨fun h => ⟨(hB x).1 (hC x h), decide_eq_true h⟩, fun h => of_decide_eq_true h.2⟩
  intro n
  induction n with
  | zero =>
      intro l hl B hB ⟨x, hx⟩
      have h1 := (hB x).1 hx
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at h1
      exact (List.not_mem_nil h1).elim
  | succ n ih =>
      intro l hl B hB ⟨x, hx⟩
      by_cases two : ∃ x y, B x ∧ B y ∧ x ≠ y
      · by_cases cut : ∃ K, Cut r B K
        · obtain ⟨K, c⟩ := cut
          obtain ⟨l1, a1, b1⟩ := shorter n l hl B K hB c.sub c.ne'
          obtain ⟨l2, a2, b2⟩ := shorter n l hl B (fun x => B x ∧ ¬ K x) hB (fun x hx => hx.1)
            (by obtain ⟨k, hk⟩ := c.ne; exact ⟨k, c.sub k hk, fun h => h.2 hk⟩)
          obtain ⟨R1, h1⟩ := ih l1 a1 K b1 c.ne
          obtain ⟨R2, h2⟩ := ih l2 a2 _ b2 c.ne'
          exact ⟨_, .ser B K R1 R2 c h1 h2⟩
        · -- for a very large threshold there are no edges, and the partition into single tasks is accepted
          obtain ⟨M, hM⟩ := bounded (w B) l
          have no : ∀ x y, ¬ Ed r w B M x y := by
            intro x y ⟨hx, hy, e⟩
            have h1 := hM x y ((hB x).1 hx) ((hB y).1 hy)
            have h2 := hM y x ((hB y).1 hy) ((hB x).1 hx)
            rcases e with e | e
            · exact absurd e.2 (Nat.not_le.2 h1)
            · exact absurd e.2 (Nat.not_le.2 h2)
          have triv : ∀ x y, Conn (Ed r w B M) x y → x = y := by
            intro x y g
            cases g with
            | refl => rfl
            | tail _ e => exact (no _ _ e).elim
          have acc : Accept r w B M := by
            obtain ⟨a, d, ha, hd, hne⟩ := two
            exact ⟨⟨a, d, ha, hd, fun g => hne (triv _ _ g)⟩, fun x _ ⟨y, hy, hne⟩ => (hne (triv _ _ hy.2).symm).elim⟩
          obtain ⟨t, ht, hmin⟩ := least (Accept r w B) M acc
          have sub : ∀ x, B x → ∃ R, Alg r w (Grp (Ed r w B t) B x) R := by
            intro x hx
            have : ∃ z, B z ∧ ¬ Grp (Ed r w B t) B x z := by
              obtain ⟨a, d, ha, hd, hne⟩ := ht.1
              by_cases h : Conn (Ed r w B t) x a
              · exact ⟨d, hd, fun g => hne ((h.symm Ed.symm).trans g.2)⟩
              · exact ⟨a, ha, fun g => h g.2⟩
            obtain ⟨l', a', b'⟩ := shorter n l hl B _ hB (fun z hz => hz.1) this
            exact ih l' a' _ b' ⟨x, hx, .refl _⟩
          let Rg : (α → Prop) → α → α → Prop := fun S => if h : ∃ R, Alg r w S R then Classical.choose h else fun _ _ => False
          refine ⟨_, .par B t Rg two (fun K c => cut ⟨K, c⟩) ht hmin fun x hx => ?_⟩
          have h := sub x hx
          simp only [Rg, dif_pos h]
          exact Classical.choose_spec h
      · exact ⟨_, .single B x fun y => ⟨fun hy => Classical.byContradiction fun hne => two ⟨y, x, hy, hx, hne⟩, fun e => e ▸ hx⟩⟩

end Recovery

#print axioms Recovery.correct_result
#print axioms Recovery.output_in_inter
#print axioms Recovery.output_series_parallel
#print axioms Recovery.output_eq_iff
#print axioms Recovery.output_exists
