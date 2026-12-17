import Mathlib

/-! # Continuous version of the geometric guarantee. -/

noncomputable section

namespace WeaklyModularCurvature

/-- `Phi c t = ∫₀ᵗ e^{-cx} dx`, in closed form. -/
def Phi (c t : ℝ) : ℝ := if c = 0 then t else (1 - Real.exp (-(c * t))) / c

end WeaklyModularCurvature
