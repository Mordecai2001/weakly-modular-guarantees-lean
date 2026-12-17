import WeaklyModularCurvature.Corollaries
import WeaklyModularCurvature.Phi

/-! # Comparison of continuous and finite geometric guarantees. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

/-- The finite bound is at least the exponential one: `Φ_c(t) ≤ φ_l(c, t/l)` for
`c ∈ [0, 1]` and `t ≤ 1`. -/
lemma Phi_le_phi (c t : ℝ) (l : ℕ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ht1 : t ≤ 1)
    (hl : 0 < l) : Phi c t ≤ phi c (t / l) l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  unfold Phi phi
  split_ifs with h
  · have : (l : ℝ) * (t / l) = t := by field_simp
    linarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h)
    apply div_le_div_of_nonneg_right _ hcpos.le
    have hle : c * t ≤ (l : ℝ) := by
      have : c * t ≤ 1 := by nlinarith
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hb := Real.one_sub_div_pow_le_exp_neg (n := l) hle
    have e : c * (t / l) = c * t / l := by ring
    rw [e]
    linarith

end WeaklyModularCurvature
