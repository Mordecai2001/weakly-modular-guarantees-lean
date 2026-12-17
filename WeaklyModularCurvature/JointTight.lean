import WeaklyModularCurvature.Joint

/-! # Block counts and gain identities used in the tightness constructions. -/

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

variable {q l : ℕ}

abbrev Item (q l : ℕ) := Fin (q * l) ⊕ (Fin l × Fin q) ⊕ Bool

def rows (q l : ℕ) : Finset (Item q l) := univ.image Sum.inl

def batch (q l i : ℕ) : Finset (Item q l) :=
  if hi : i < l then univ.image (fun a : Fin q => Sum.inr (Sum.inl (⟨i, hi⟩, a))) else ∅

lemma mem_batch {i : ℕ} (hi : i < l) (x : Item q l) :
    x ∈ batch q l i ↔ ∃ a : Fin q, Sum.inr (Sum.inl (⟨i, hi⟩, a)) = x := by
  simp [batch, hi]

lemma rows_card (q l : ℕ) : (rows q l).card = q * l := by
  simp [rows, card_image_of_injective _ Sum.inl_injective]

end WeaklyModularCurvature.JT
