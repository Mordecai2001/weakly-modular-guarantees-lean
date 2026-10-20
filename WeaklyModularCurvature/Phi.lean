import Mathlib

/-!
# The function `Φ_c(t) = (1 - e^{-ct})/c`

The exponential bounds of Theorems 1 and 2 are `Φ_α(γη)` and `γη Φ_c(γη)` with
`c = 1 - η(1-β)`, and their special cases, with `Φ_0(t) = t`. The two-ratio forms read
`Φ_α(γη_q)` and `γη_∅ Φ_c(γη_q)`.
-/

noncomputable section

namespace WeaklyModularCurvature

/-- `Phi c t = ∫₀ᵗ e^{-cx} dx`, in closed form. -/
def Phi (c t : ℝ) : ℝ := if c = 0 then t else (1 - Real.exp (-(c * t))) / c

lemma one_sub_mul_Phi (c t : ℝ) : 1 - c * Phi c t = Real.exp (-(c * t)) := by
  unfold Phi
  split_ifs with h
  · simp [h]
  · field_simp
    ring

lemma Phi_zero (c : ℝ) : Phi c 0 = 0 := by
  unfold Phi; split_ifs <;> simp

lemma Phi_add (c s t : ℝ) :
    Phi c (s + t) = Phi c s + Real.exp (-(c * s)) * Phi c t := by
  unfold Phi
  split_ifs with h
  · simp [h]
  · rw [show -(c * (s + t)) = -(c * s) + -(c * t) by ring, Real.exp_add]
    field_simp
    ring

lemma Phi_le (c t : ℝ) (hc : 0 ≤ c) : Phi c t ≤ t := by
  unfold Phi
  split_ifs with h
  · exact le_refl t
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
    rw [div_le_iff₀ hcpos]
    have := Real.add_one_le_exp (-(c * t))
    linarith

lemma Phi_nonneg (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) : 0 ≤ Phi c t := by
  unfold Phi
  split_ifs with h
  · exact ht
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
    apply div_nonneg _ hcpos.le
    have : Real.exp (-(c * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    linarith

lemma exp_neg_le_one (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) : Real.exp (-(c * t)) ≤ 1 := by
  rw [Real.exp_le_one_iff]; nlinarith

/-- Concavity bound: `Φ(a) - Φ(b) ≤ e^{-cb} (a - b)` and `Φ(b) ≤ Φ(a)` for `a ≥ b`. -/
lemma Phi_sub_le (c a b : ℝ) (hc : 0 ≤ c) :
    Phi c a - Phi c b ≤ Real.exp (-(c * b)) * (a - b) := by
  have h := Phi_add c b (a - b)
  rw [show b + (a - b) = a by ring] at h
  rw [h]
  have := Phi_le c (a - b) hc
  have he := Real.exp_pos (-(c * b))
  nlinarith

lemma Phi_mono (c a b : ℝ) (hc : 0 ≤ c) (hba : b ≤ a) : Phi c b ≤ Phi c a := by
  have h := Phi_add c b (a - b)
  rw [show b + (a - b) = a by ring] at h
  rw [h]
  have := Phi_nonneg c (a - b) hc (by linarith)
  have he := Real.exp_pos (-(c * b))
  nlinarith

end WeaklyModularCurvature
