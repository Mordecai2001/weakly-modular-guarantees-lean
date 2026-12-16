import WeaklyModularCurvature.Joint

/-!
# Attainment of the joint guarantee on submodular functions

The objective counts optimal rows plus the contributions of disjoint greedy
blocks. The overlap with the rows stops as soon as the residual reaches r.
-/

noncomputable section
open Finset
namespace WeaklyModularCurvature.JT

variable {V : Type} [DecidableEq V]

/-- Number of chosen items from a block, as a real. -/
def cnt (B S : Finset V) : ℝ := ((S ∩ B).card : ℝ)

lemma cnt_nonneg (B S : Finset V) : 0 ≤ cnt B S := Nat.cast_nonneg _

lemma cnt_le (B S : Finset V) : cnt B S ≤ B.card := by
  unfold cnt
  exact_mod_cast (card_le_card (inter_subset_right (s₁ := S) (s₂ := B)))

lemma cnt_mono (B : Finset V) {S U : Finset V} (h : S ⊆ U) : cnt B S ≤ cnt B U := by
  unfold cnt
  exact_mod_cast (card_le_card (inter_subset_inter h (Subset.refl B)))

lemma cnt_add (B : Finset V) {S T : Finset V} (h : Disjoint S T) :
    cnt B (S ∪ T) = cnt B S + cnt B T := by
  simp [cnt, union_inter_distrib_right, card_union_of_disjoint
    (h.mono (inter_subset_left (s₂ := B)) (inter_subset_left (s₂ := B)))]

lemma cnt_gain (B S : Finset V) (j : V) (hj : j ∉ S) :
    gain (cnt B) S j = if j ∈ B then 1 else 0 := by
  rw [gain, ← singleton_union, cnt_add B (disjoint_singleton_left.mpr hj)]
  by_cases hb : j ∈ B <;> simp [cnt, hb]

lemma cnt_sum (B : Finset V) {S T : Finset V} (h : Disjoint S T) :
    ∑ j ∈ T, gain (cnt B) S j = cnt B T := by
  rw [sum_congr rfl (fun j hj => cnt_gain B S j (disjoint_right.mp h hj))]
  simp [cnt]

/-- Inside a block, the first marginal is one and all later marginals are b. -/
def shape (b m : ℝ) := b * m + if m = 0 then 0 else 1 - b
def step (b m : ℝ) := if m = 0 then 1 else b
def block (B : Finset V) (b : ℝ) (S : Finset V) := shape b (cnt B S)

lemma shape_mono {b x y : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) :
    shape b x ≤ shape b y := by
  have := mul_le_mul_of_nonneg_left h hb
  unfold shape
  split_ifs <;> first | linarith | grind

lemma block_gain (B : Finset V) (b : ℝ) (S : Finset V) (j : V) (hj : j ∉ S) :
    gain (block B b) S j = step b (cnt B S) * gain (cnt B) S j := by
  have he := cnt_gain B S j hj
  rw [he]
  unfold gain at he
  unfold gain block shape step
  have := cnt_nonneg B S
  by_cases hjB : j ∈ B
  · rw [ite_eq_left hjB] at he ⊢
    rw [ite_eq_right (show cnt B (insert j S) ≠ 0 by linarith)]
    rw [show cnt B (insert j S) = cnt B S + 1 by linarith]
    split_ifs <;> ring
  · rw [ite_eq_right hjB] at he ⊢
    rw [show cnt B (insert j S) = cnt B S by linarith]
    ring

lemma block_ratio (B : Finset V) (b r : ℝ) (hb : 0 ≤ b) (hr : r ≤ 1) (hbr : b ≤ r)
    (hfull : b * B.card + (1 - b) = r * B.card) : SupermodRatioAll (block B b) r := by
  intro S T h
  rw [sum_congr rfl (fun j hj => block_gain B b S j (disjoint_right.mp h hj)),
      ← mul_sum, cnt_sum B h]
  unfold block
  rw [cnt_add B h]
  have hm := cnt_nonneg B S
  have hn := cnt_nonneg B T
  have hcap := mul_le_mul_of_nonneg_left (cnt_le B T) (sub_nonneg.mpr hbr)
  by_cases hz : cnt B S = 0
  · rw [hz]
    by_cases ht : cnt B T = 0
    · simp [ht]
    · simp [shape, step, ht]; linarith
  · have hs : cnt B S + cnt B T ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hm (Ne.symm hz)) hn)
    simp only [step, shape, ite_eq_right hz, ite_eq_right hs]
    linarith [mul_le_mul_of_nonneg_right hr (mul_nonneg hb hn)]

lemma cnt_empty (B S : Finset V) (h : Disjoint S B) : cnt B S = 0 := by
  simp [cnt, disjoint_iff_inter_eq_empty.mp h]

lemma cnt_full (B S : Finset V) (h : B ⊆ S) : cnt B S = B.card := by
  simp [cnt, inter_eq_right.mpr h]

lemma block_mono (B : Finset V) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {S T : Finset V} (h : S ⊆ T) : block B b S ≤ block B b T :=
  shape_mono hb hb1 (cnt_nonneg B S) (cnt_mono B h)

lemma block_dr (B : Finset V) {b : ℝ} (hb1 : b ≤ 1) {S T : Finset V}
    (h : S ⊆ T) {j : V} (hj : j ∉ T) : gain (block B b) T j ≤ gain (block B b) S j := by
  have hjs : j ∉ S := fun m => hj (h m)
  rw [block_gain B b T j hj, block_gain B b S j hjs, cnt_gain B T j hj, cnt_gain B S j hjs]
  have hm := cnt_mono B h
  have hn := cnt_nonneg B S
  by_cases h' : j ∈ B
  · simp only [ite_eq_left h', mul_one, step]
    split_ifs <;> first | linarith | grind
  · simp [h']

/-- A disjoint nested pair fixes the global curvature without changing the run. -/
def extra (z t : V) (r : ℝ) (S : Finset V) : ℝ :=
  if z ∈ S then r else if t ∈ S then r * (1 - r) else 0

lemma extra_bounds (z t : V) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ S T : Finset V, S ⊆ T → extra z t r S ≤ extra z t r T) ∧
    WeaklyDRSubmodular (extra z t r) 1 ∧ SupermodRatioAll (extra z t r) r := by
  have hp : 0 ≤ r * (1 - r) := mul_nonneg hr (sub_nonneg.mpr hr1)
  have hc : r * (1 - r) ≤ r := by nlinarith
  have he (S : Finset V) (j : V) (hj : j ∉ S) :
      gain (extra z t r) S j =
        (if j = z then r - extra z t r S else 0) +
        (if j = t then if z ∈ S ∨ z = t then 0 else r * (1 - r) else 0) := by
    simp only [gain, extra, mem_insert]
    split_ifs <;> grind
  refine ⟨?_, ?_, ?_⟩
  · intro S T h
    unfold extra
    split_ifs <;> grind
  · intro S T j h hj
    simp only [gain, one_mul, extra, mem_insert]
    split_ifs <;> grind
  · intro S T h
    rw [sum_congr rfl (fun j hj => he S j (disjoint_right.mp h hj)), sum_add_distrib]
    simp only [sum_ite_eq', extra, mem_union]
    have hp' := mul_le_mul_of_nonneg_right hr1 hp
    have hc' := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.mpr hc)
    have hd := disjoint_left.mp h
    split_ifs <;> grind

/-- The contribution of block B falls as optimal rows are added. -/
def term (O B : Finset V) (b w u : ℝ) (S : Finset V) :=
  (w - cnt O S * u) * block B b S

lemma term_gain (O B : Finset V) (b w u : ℝ) (S : Finset V) (j : V)
    (hd : Disjoint O B) (hj : j ∉ S) :
    gain (term O B b w u) S j =
    (w - cnt O S*u)*gain (block B b) S j - u*block B b S * gain (cnt O) S j := by
  by_cases h : j ∈ O
  · have nj := disjoint_left.mp hd h
    have hg := block_gain B b S j hj
    rw [cnt_gain B S j hj, ite_eq_right nj, mul_zero] at hg
    rw [hg]
    unfold gain at hg ⊢
    unfold term
    rw [sub_eq_zero.mp hg]; ring
  · rw [cnt_gain O S j hj, ite_eq_right h]
    have hg := cnt_gain O S j hj
    rw [ite_eq_right h] at hg
    unfold gain at hg ⊢
    unfold term
    rw [sub_eq_zero.mp hg]; ring

/-- Data shared by the set-function and greedy-run arguments. The construction
below supplies these fields for every admissible q, l and r. -/
structure Model (V : Type) [DecidableEq V] (q l : ℕ) (r : ℝ) where
  O : Finset V
  Q : ℕ → Finset V
  z : V
  t : V
  b : ℝ
  w : ℕ → ℝ
  u : ℕ → ℝ
  hr : 0 < r
  hr1 : r < 1
  hb : 0 ≤ b
  hbr : b ≤ r
  full : b * q + (1 - b) = r * q
  hq : 0 < q
  hl : 0 < l
  co : O.card = q * l
  cq : ∀ i < l, (Q i).card = q
  dis : ∀ i < l, Disjoint O (Q i)
  sep : ∀ i < l, ∀ j < l, i ≠ j → Disjoint (Q i) (Q j)
  fresh : ∀ j, j = z ∨ j = t → j ∉ O ∧ ∀ i < l, j ∉ Q i
  diff : t ≠ z
  uw : ∀ i < l, 0 ≤ u i ∧ O.card * u i ≤ w i
  total : ∑ i ∈ range l, u i * (r * q) ≤ 1 - r
  wt : ∀ i < l, w i = max (1 - jointY 1 0 r l i) r
  residual : ∀ i < l, 1 - ∑ j ∈ range i, u j * (r * q) = w i

namespace Model
variable {q l : ℕ} {r : ℝ} (D : Model V q l r)

/-- Each selected row contributes one. A block's effective scale is its
singleton weight minus its share for each already covered row. -/
def f (S : Finset V) : ℝ :=
  cnt D.O S + extra D.z D.t r S +
    ∑ i ∈ range l, term D.O (D.Q i) D.b (D.w i) (D.u i) S
def left (S : Finset V) : ℝ :=
  1 - ∑ i ∈ range l, D.u i * block (D.Q i) D.b S

lemma b1 : D.b ≤ 1 := D.hbr.trans D.hr1.le

lemma coeff (S : Finset V) (i : ℕ) (hi : i < l) :
    0 ≤ D.w i - cnt D.O S * D.u i :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (cnt_le _ _) (D.uw i hi).1).trans (D.uw i hi).2)

lemma done_block (i : ℕ) (hi : i < l) (S : Finset V) (h : D.Q i ⊆ S) :
    block (D.Q i) D.b S = r * q := by
  have hp : (q : ℝ) ≠ 0 := by exact_mod_cast D.hq.ne'
  rw [block, cnt_full _ _ h, D.cq i hi, shape, ite_eq_right hp, D.full]

lemma left_anti {S T : Finset V} (h : S ⊆ T) : D.left T ≤ D.left S := by
  apply sub_le_sub_left
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (block_mono _ D.hb D.b1 h)
    (D.uw i (mem_range.mp hi)).1

lemma left_bounds (S : Finset V) : r ≤ D.left S ∧ D.left S ≤ 1 := by
  constructor
  · have h : (∑ i ∈ range l, D.u i * block (D.Q i) D.b S) ≤ 1 - r := by
      refine le_trans (sum_le_sum ?_) D.total
      intro i hi
      have h' := mem_range.mp hi
      apply mul_le_mul_of_nonneg_left _ (D.uw i h').1
      rw [← D.done_block i h' (S ∪ D.Q i) subset_union_right]
      exact block_mono _ D.hb D.b1 subset_union_left
    unfold left; linarith
  · apply (D.left_anti (empty_subset S)).trans
    simp [left, block, cnt, shape]

lemma gain_eq (S : Finset V) (j : V) (hj : j ∉ S) :
    gain D.f S j = D.left S * gain (cnt D.O) S j + gain (extra D.z D.t r) S j +
    ∑ i ∈ range l, (D.w i - cnt D.O S * D.u i) * gain (block (D.Q i) D.b) S j := by
  have h : gain D.f S j = gain (cnt D.O) S j + gain (extra D.z D.t r) S j +
      ∑ i ∈ range l, gain (term D.O (D.Q i) D.b (D.w i) (D.u i)) S j := by
    simp only [gain, f, sum_sub_distrib]; ring
  rw [h, sum_congr rfl (fun i hi => term_gain _ _ _ _ _ S j (D.dis i (mem_range.mp hi)) hj),
      sum_sub_distrib, left, sub_mul, sum_mul]
  ring

lemma increment (S T : Finset V) :
    D.f T - D.f S = D.left T * (cnt D.O T - cnt D.O S) +
    (extra D.z D.t r T - extra D.z D.t r S) +
    ∑ i ∈ range l, (D.w i - cnt D.O S * D.u i) *
      (block (D.Q i) D.b T - block (D.Q i) D.b S) := by
  unfold f left term
  rw [sub_mul, sum_mul]
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  simp only [mul_comm, mul_left_comm]
  ring

lemma mono (S T : Finset V) (h : S ⊆ T) : D.f S ≤ D.f T := by
  apply sub_nonneg.mp
  rw [D.increment S T]
  have he := (extra_bounds D.z D.t D.hr.le D.hr1.le).1 S T h
  exact add_nonneg (add_nonneg (mul_nonneg (D.hr.le.trans (D.left_bounds T).1)
    (sub_nonneg.mpr (cnt_mono _ h))) (sub_nonneg.mpr he))
    (sum_nonneg fun i hi => mul_nonneg (D.coeff S i (mem_range.mp hi))
      (sub_nonneg.mpr (block_mono _ D.hb D.b1 h)))

lemma dr : WeaklyDRSubmodular D.f 1 := by
  intro S T j h hj
  have hs : j ∉ S := fun hjS => hj (h hjS)
  rw [one_mul, D.gain_eq S j hs, D.gain_eq T j hj, cnt_gain D.O S j hs, cnt_gain D.O T j hj]
  have he := (extra_bounds D.z D.t D.hr.le D.hr1.le).2.1 S T j h hj
  rw [one_mul] at he
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (D.left_anti h) ?_) he) ?_
  · split <;> norm_num
  · refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    exact mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_right (cnt_mono _ h)
        (D.uw i hi').1) _) (block_dr _ D.b1 h hj)
      (sub_nonneg.mpr (block_mono _ D.hb D.b1 (subset_insert j T))) (D.coeff S i hi')

/-- Account for the new block items first and the optimal rows last.
The unallocated portion of every row is at least r. -/
lemma ratio : SupermodRatioAll D.f r := by
  intro S T h
  rw [D.increment S (S ∪ T),
      sum_congr rfl (fun j hj => D.gain_eq S j (disjoint_right.mp h hj)),
      sum_add_distrib, sum_add_distrib, ← mul_sum, cnt_sum D.O h, cnt_add D.O h,
      add_sub_cancel_left, mul_add, mul_add, sum_comm (s := T) (t := range l)]
  refine add_le_add (add_le_add ?_ ((extra_bounds D.z D.t D.hr.le D.hr1.le).2.2 S T h)) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right D.hr.le
      (D.left_bounds S).2) (D.left_bounds _).1) (cnt_nonneg _ _)
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (block_ratio _ D.b r D.hb D.hr1.le D.hbr
      (by rw [D.cq i hi']; exact D.full) S T h) (D.coeff S i hi')

lemma mem_run (a : V) (i : ℕ) :
    a ∈ runA D.Q i ↔ ∃ j < i, a ∈ D.Q j := by
  induction i with
  | zero => simp [runA]
  | succ i ih =>
    rw [runA_succ, mem_union, ih]
    constructor
    · rintro (⟨j, hj, ha⟩ | ha)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨i, by omega, ha⟩
    · rintro ⟨j, hj, ha⟩
      by_cases h : j = i
      · exact Or.inr (h ▸ ha)
      · exact Or.inl ⟨j, by omega, ha⟩

lemma future {i j : ℕ} (hij : i ≤ j) (hj : j < l) : Disjoint (runA D.Q i) (D.Q j) := by
  apply disjoint_left.mpr
  intro a ha
  obtain ⟨k, hk, h⟩ := (D.mem_run a i).mp ha
  exact disjoint_left.mp (D.sep k (by omega) j hj (by omega)) h

lemma no_rows (i : ℕ) (hi : i ≤ l) : Disjoint (runA D.Q i) D.O := by
  apply disjoint_left.mpr
  intro a ha
  obtain ⟨j, hj, h⟩ := (D.mem_run a i).mp ha
  exact disjoint_right.mp (D.dis j (by omega)) h

lemma sum_run (c : ℕ → ℝ) (i : ℕ) (hi : i ≤ l) :
    ∑ j ∈ range l, c j * block (D.Q j) D.b (runA D.Q i) =
    ∑ j ∈ range i, c j * (r * q) := by
  rw [← sum_subset (range_mono hi) (f := fun j => c j * block (D.Q j) D.b (runA D.Q i)) ?_]
  · apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [D.done_block j (by omega) _ (fun a ha => (D.mem_run a i).mpr ⟨j, h, ha⟩)]
  · intro j hj hn
    have h := D.future (le_of_not_gt (mt mem_range.mpr hn)) (mem_range.mp hj)
    simp [block, cnt_empty _ _ h, shape]

lemma away {a : V} (ha : a = D.z ∨ a = D.t) {i : ℕ} (hi : i ≤ l) :
    a ∉ runA D.Q i := by
  intro h
  obtain ⟨j, hj, h'⟩ := (D.mem_run a i).mp h
  exact (D.fresh a ha).2 j (by omega) h'

lemma run_value (i : ℕ) (hi : i ≤ l) :
    D.f (runA D.Q i) = ∑ j ∈ range i, D.w j * (r * q) := by
  have hz := D.away (Or.inl rfl) hi
  have ht := D.away (Or.inr rfl) hi
  simp only [f, cnt_empty _ _ (D.no_rows i hi), term, extra, ite_eq_right hz, ite_eq_right ht,
    zero_mul, sub_zero, zero_add, D.sum_run D.w i hi]

lemma hit_gain {a : V} {i j : ℕ} (hij : i ≤ j) (hj : j < l) (ha : a ∈ D.Q j) :
    gain D.f (runA D.Q i) a = D.w j := by
  have hi := hij.trans hj.le
  have hn := disjoint_right.mp (D.future hij hj) ha
  have hO := disjoint_right.mp (D.dis j hj) ha
  have hz : D.z ∉ insert a (runA D.Q i) := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => (D.fresh a (Or.inl h.symm)).2 j hj ha, D.away (Or.inl rfl) hi⟩
  have ht : D.t ∉ insert a (runA D.Q i) := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => (D.fresh a (Or.inr h.symm)).2 j hj ha, D.away (Or.inr rfl) hi⟩
  have he : gain (extra D.z D.t r) (runA D.Q i) a = 0 := by
    rw [gain, extra, extra]
    simp only [ite_eq_right hz, ite_eq_right ht, ite_eq_right (D.away (Or.inl rfl) hi),
      ite_eq_right (D.away (Or.inr rfl) hi), sub_self]
  rw [D.gain_eq _ _ hn, cnt_gain _ _ _ hn, ite_eq_right hO, he,
      cnt_empty _ _ (D.no_rows i hi), sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [block_gain _ _ _ _ hn, cnt_gain _ _ _ hn, ite_eq_left ha,
        cnt_empty _ _ (D.future hij hj)]
    simp [step]
  · intro k hk hkj
    have hm := disjoint_right.mp (D.sep k (mem_range.mp hk) j hj hkj) ha
    rw [block_gain _ _ _ _ hn, cnt_gain _ _ _ hn, ite_eq_right hm]
    ring

lemma w_anti {i j : ℕ} (hij : i ≤ j) (hj : j < l) : D.w j ≤ D.w i := by
  rw [← D.residual j hj, ← D.residual i (by omega)]
  apply sub_le_sub_left
  refine sum_le_sum_of_subset_of_nonneg (range_mono hij) ?_
  intro k hk _
  exact mul_nonneg (D.uw k ((mem_range.mp hk).trans hj)).1
    (mul_nonneg D.hr.le (Nat.cast_nonneg _))

lemma marginal_le {i : ℕ} (hi : i < l) {a : V} (ha : a ∉ runA D.Q i) :
    gain D.f (runA D.Q i) a ≤ D.w i := by
  by_cases hm : ∃ j < l, a ∈ D.Q j
  · obtain ⟨j, hj, h⟩ := hm
    have hij : i ≤ j := le_of_not_gt fun h' => ha ((D.mem_run a i).mpr ⟨j, h', h⟩)
    rw [D.hit_gain hij hj h]
    exact D.w_anti hij hj
  push Not at hm
  rw [D.gain_eq _ _ ha, cnt_gain _ _ _ ha, sum_eq_zero (fun j hj => by
    rw [block_gain _ _ _ _ ha, cnt_gain _ _ _ ha, ite_eq_right (hm j (mem_range.mp hj))]
    ring), add_zero, left, D.sum_run D.u i hi.le, D.residual i hi]
  have hz := D.away (Or.inl rfl) hi.le
  have ht := D.away (Or.inr rfl) hi.le
  have hr := D.hr
  have hw : r ≤ D.w i := by rw [D.wt i hi]; exact le_max_right _ _
  unfold gain extra
  simp only [mem_insert, hz, ht, or_false, ite_false, sub_zero]
  by_cases h : a ∈ D.O
  · have hn : D.z ≠ a := fun e => (D.fresh a (Or.inl e.symm)).1 h
    have hn' : D.t ≠ a := fun e => (D.fresh a (Or.inr e.symm)).1 h
    simp [h, hn, hn']
  · rw [ite_eq_right h, mul_zero, zero_add]
    split_ifs <;> nlinarith [sq_nonneg r]

lemma attained (i : ℕ) (hi : i ≤ l) : D.f (runA D.Q i) = jointY 1 0 r l i * D.O.card := by
  rw [D.run_value i hi]
  induction i with
  | zero => simp [jointY]
  | succ i ih =>
    rw [sum_range_succ, ih (by omega), D.wt i hi, jointY_succ, D.co]
    have hl : (l : ℝ) ≠ 0 := by exact_mod_cast D.hl.ne'
    push_cast
    simp only [one_mul, zero_mul, sub_zero]
    field_simp

lemma f_zero : D.f ∅ = 0 := by simp [f, cnt, extra, term, block, shape]

lemma goal_value : D.f D.O = D.O.card := by
  have hz := (D.fresh D.z (Or.inl rfl)).1
  have ht := (D.fresh D.t (Or.inr rfl)).1
  rw [f, sum_eq_zero (fun i hi => by
    simp [term, block, cnt_empty _ _ (D.dis i (mem_range.mp hi)), shape])]
  simp [extra, hz, ht, cnt]

lemma optimal (T : Finset V) (h : T.card ≤ q * l) : D.f T ≤ D.f D.O := by
  have a := submodRatio_of_DR _ 1 D.dr T.card ∅ T (disjoint_empty_left _) le_rfl
  rw [one_mul, empty_union, D.f_zero, sub_zero] at a
  rw [D.goal_value, D.co]
  calc
    _ ≤ _ := a
    _ ≤ ∑ _j ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      have hh := D.marginal_le D.hl (a := j) (by simp [runA])
      simpa [runA, D.wt 0 D.hl, jointY, max_eq_left D.hr1.le] using hh
    _ ≤ _ := by simpa using (Nat.cast_le.mpr h : (T.card : ℝ) ≤ ↑(q * l))

lemma best_ratio (e : ℝ) (he : SupermodRatioAll D.f e) : e ≤ r := by
  have h := he ∅ (D.Q 0) (disjoint_empty_left _)
  have hw : D.w 0 = 1 := by simp [D.wt 0 D.hl, jointY, max_eq_left D.hr1.le]
  have hf : D.f (∅ ∪ D.Q 0) = r * q := by
    change D.f (runA D.Q 1) = _
    rw [D.run_value 1 D.hl]
    simp [hw]
  have hg : ∀ j ∈ D.Q 0, gain D.f ∅ j = 1 := fun j hj =>
    (D.hit_gain (le_refl 0) D.hl hj).trans hw
  rw [hf, D.f_zero, sub_zero, sum_congr rfl hg, sum_const, nsmul_eq_mul, mul_one,
    D.cq 0 D.hl] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast D.hq : (0 : ℝ) < q)

lemma nested (S : Finset V) (h : S ⊆ {D.z, D.t}) :
    D.f S = extra D.z D.t r S := by
  have aux (a : V) (ha : a ∈ S) := D.fresh a (by simpa using h ha)
  have ho : Disjoint S D.O := disjoint_left.mpr fun a ha => (aux a ha).1
  rw [f, cnt_empty _ _ ho, sum_eq_zero (fun i hi => by
    have hd : Disjoint S (D.Q i) := disjoint_left.mpr fun a ha =>
      (aux a ha).2 i (mem_range.mp hi)
    simp [term, block, cnt_empty _ _ hd, shape])]
  ring

lemma best_curvature (a : ℝ) (ha : WeaklyDRSupermodular D.f (1 - a)) : 1 ≤ a := by
  have h := ha ∅ {D.z} D.t (empty_subset _) (by simp [D.diff])
  rw [gain, gain, D.f_zero, D.nested _ (by simp), D.nested _ (by grind),
    D.nested _ (by simp)] at h
  have hd := D.diff.symm
  have he : (1 - a) * (r * (1 - r)) ≤ 0 := by simpa [extra, hd] using h
  have hpos := mul_pos D.hr (sub_pos.mpr D.hr1)
  by_contra! hn
  exact (not_lt.mpr he) (mul_pos (sub_pos.mpr hn) hpos)

end Model

/-- Marginal at the start of a round, in units of an optimal row. -/
def rate (r : ℝ) (l i : ℕ) := max (1 - jointY 1 0 r l i) r

/-- Amount of a block allocated to each row, per unit of shape. -/
def share (r : ℝ) (q l i : ℕ) := (rate r l i - rate r l (i + 1)) / (r * q)

variable {r : ℝ} {q l : ℕ}

lemma rate_zero (hr : r ≤ 1) (l : ℕ) : rate r l 0 = 1 := by
  simp [rate, jointY, max_eq_left hr]

lemma shares (hr : 0 < r) (hr1 : r < 1) (hq : 0 < q) (l n : ℕ) :
    ∑ i ∈ range n, share r q l i * (r * q) = 1 - rate r l n := by
  have h : r * (q : ℝ) ≠ 0 := by positivity
  simp only [share, div_mul_cancel₀ _ h]
  rw [sum_range_sub', rate_zero hr1.le]

lemma share_bounds (hr : 0 < r) (hq : 0 < q) (hl : 0 < l) (i : ℕ) :
    0 ≤ share r q l i ∧ (↑(q * l) : ℝ) * share r q l i ≤ rate r l i := by
  have he : jointY 1 0 r l (i + 1) = jointY 1 0 r l i + r / l * rate r l i := by
    simp [jointY_succ, rate]
  have hw : r ≤ rate r l i := le_max_right _ _
  have hp := mul_nonneg (div_nonneg hr.le (Nat.cast_nonneg l)) (hr.le.trans hw)
  have h1 : rate r l (i + 1) ≤ rate r l i := by
    unfold rate at *
    rw [he]
    exact max_le (by linarith [le_max_left (1 - jointY 1 0 r l i) r]) hw
  have h2 : rate r l i - rate r l (i + 1) ≤ r / l * rate r l i := by
    rw [sub_le_iff_le_add]
    apply max_le
    · have := le_max_left (1 - jointY 1 0 r l (i + 1)) r
      change 1 - jointY 1 0 r l (i + 1) ≤ rate r l (i + 1) at this
      rw [he] at this
      linarith
    · have h : r ≤ rate r l (i + 1) := le_max_right _ _
      linarith
  unfold share
  refine ⟨div_nonneg (sub_nonneg.mpr h1) (by positivity), ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2
    (show 0 ≤ r * (q : ℝ) by positivity)) (Nat.cast_nonneg _))
  push_cast
  apply le_of_eq
  field_simp

abbrev Item (q l : ℕ) := Fin (q * l) ⊕ (Fin l × Fin q) ⊕ Bool

def rows (q l : ℕ) : Finset (Item q l) := univ.image Sum.inl

def batch (q l i : ℕ) : Finset (Item q l) :=
  if hi : i < l then univ.image (fun a : Fin q => Sum.inr (Sum.inl (⟨i, hi⟩, a))) else ∅

lemma mem_batch {i : ℕ} (hi : i < l) (x : Item q l) :
    x ∈ batch q l i ↔ ∃ a : Fin q, Sum.inr (Sum.inl (⟨i, hi⟩, a)) = x := by
  simp [batch, hi]

lemma rows_card (q l : ℕ) : (rows q l).card = q * l := by
  simp [rows, card_image_of_injective _ Sum.inl_injective]

def make (hq : 2 ≤ q) (hl : 0 < l) (hr : 0 < r) (hr1 : r < 1) (hqr : 1 ≤ r * q) :
    Model (Item q l) q l r where
  O := rows q l
  Q := batch q l
  z := Sum.inr (Sum.inr false)
  t := Sum.inr (Sum.inr true)
  b := (r * q - 1) / (q - 1 : ℝ)
  w := rate r l
  u := share r q l
  hr := hr
  hr1 := hr1
  hb := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  hbr := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < q - 1)).mpr
    linarith
  full := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hh : (q : ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  hq := by omega
  hl := hl
  co := rows_card q l
  cq := by
    intro i hi
    rw [batch, dite_eq_left hi, card_image_of_injective]
    · simp
    · intro a b h
      simpa using h
  dis := by
    intro i hi
    apply disjoint_right.mpr
    intro x hx
    obtain ⟨a, rfl⟩ := (mem_batch hi x).mp hx
    simp [rows]
  sep := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, rfl⟩ := (mem_batch hi x).mp hx
    obtain ⟨b, he⟩ := (mem_batch hj _).mp hy
    have hji : (⟨j, hj⟩ : Fin l) = ⟨i, hi⟩ := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj he))
    exact hn (congrArg (fun x : Fin l => x.val) hji.symm)
  fresh := by
    rintro j (rfl | rfl) <;> constructor
    · simp [rows]
    · intro i hi
      simp [batch, hi]
    · simp [rows]
    · intro i hi
      simp [batch, hi]
  diff := by simp
  uw := by
    intro i _
    rw [rows_card]
    exact share_bounds hr (by omega) hl i
  total := by
    rw [shares hr hr1 (by omega)]
    exact sub_le_sub_left (le_max_right _ _) _
  wt := fun _ _ => rfl
  residual := by
    intro i _
    rw [shares hr hr1 (by omega), sub_sub_cancel]

end WeaklyModularCurvature.JT

namespace WeaklyModularCurvature
open JT

/-- Attainment for every batch size, every positive number of rounds and
every ratio from 1/q up to (but excluding) one, for submodular objectives. -/
theorem joint_attained (q l : ℕ) (r : ℝ) (hq : 2 ≤ q) (hl : 0 < l)
    (hr : 0 < r) (hr1 : r < 1) (hqr : 1 ≤ r * q) :
    ∃ (F : Finset (Item q l) → ℝ) (Q : ℕ → Finset (Item q l)) (O : Finset (Item q l)),
      NormalizedMonotone F ∧ WeaklyDRSubmodular F 1 ∧
      SupermodRatioAll F r ∧ (∀ e, SupermodRatioAll F e → e ≤ r) ∧
      WeaklyDRSupermodular F (1 - 1) ∧ (∀ a, WeaklyDRSupermodular F (1 - a) → 1 ≤ a) ∧
      O.card = q * l ∧ 0 < F O ∧ (∀ T : Finset (Item q l), T.card ≤ q * l → F T ≤ F O) ∧
      (∀ i < l, (Q i).card = q) ∧ (∀ i < l, Disjoint (Q i) (runA Q i)) ∧
      (∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) ∧
      (∀ i ≤ l, F (runA Q i) = jointY 1 0 r l i * F O) := by
  let D := make hq hl hr hr1 hqr
  refine ⟨D.f, D.Q, D.O, ⟨D.f_zero, D.mono⟩, D.dr, D.ratio, D.best_ratio, ?_, D.best_curvature,
    D.co, ?_, D.optimal, D.cq, fun i hi => (D.future le_rfl hi).symm, ?_, ?_⟩
  · intro S U j _ _
    rw [sub_self, zero_mul]
    exact gain_nonneg _ D.mono _ _
  · rw [D.goal_value, D.co]
    have hq0 : 0 < q := by omega
    positivity
  · intro i hi a ha b hb _
    rw [D.hit_gain (le_refl i) hi ha]
    exact D.marginal_le hi hb
  · intro i hi
    rw [D.attained i hi, D.goal_value]

end WeaklyModularCurvature
