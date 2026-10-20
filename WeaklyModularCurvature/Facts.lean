import Mathlib

/-!
# The facts F1 to F3 used in the proofs

F1 to F3 are Mathlib theorems, restated here in the form in which the proofs use them.
-/

noncomputable section

namespace WeaklyModularCurvature

/-- **F1.** `(1-y)^r ≥ 1 - r y` for `y ∈ [0,1]`. -/
theorem F1 (y : ℝ) (r : ℕ) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 1 - r * y ≤ (1 - y) ^ r := by
  have h := one_add_le_pow_of_two_add_nonneg (show (0 : ℝ) ≤ 2 + -y by linarith) r
  rw [show (1 : ℝ) + -y = 1 - y by ring] at h
  linarith

/-- **F2.** `b^n - a^n = (b - a) Σ_{j<n} b^j a^{n-1-j}`, Mathlib's `geom_sum₂_mul`. -/
theorem F2 (a b : ℝ) (n : ℕ) :
    b ^ n - a ^ n = (b - a) * ∑ j ∈ Finset.range n, b ^ j * a ^ (n - 1 - j) := by
  rw [mul_comm]
  exact (geom_sum₂_mul b a n).symm

/-- **F3.** `(1 - x/n)^n ≤ e^{-x}` for `0 ≤ x ≤ n`. -/
theorem F3 (x : ℝ) (n : ℕ) (hxn : x ≤ n) : (1 - x / n) ^ n ≤ Real.exp (-x) :=
  Real.one_sub_div_pow_le_exp_neg hxn

end WeaklyModularCurvature
