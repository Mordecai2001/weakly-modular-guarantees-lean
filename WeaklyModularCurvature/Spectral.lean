import Mathlib

/-! # Empty-base ratio from a spectral upper bound -/
noncomputable section
open Matrix
open scoped MatrixOrder
namespace WeaklyModularCurvature.Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C D H : Matrix ι ι ℝ}

theorem reverse (c : C.PosDef) (d : D.PosDef) (h : (D - C).PosSemidef) :
    (C⁻¹ - D⁻¹).PosSemidef := by
  have p := (c.posSemidef.mul_mul_conjTranspose_same (C⁻¹ - D⁻¹)).add
    (h.mul_mul_conjTranspose_same D⁻¹)
  have e : C⁻¹ * C = 1 := nonsing_inv_mul _ (ne_of_gt c.det_pos).isUnit
  have f : C * C⁻¹ = 1 := mul_nonsing_inv _ (ne_of_gt c.det_pos).isUnit
  have g : D⁻¹ * D = 1 := nonsing_inv_mul _ (ne_of_gt d.det_pos).isUnit
  rw [conjTranspose_sub,c.inv.isHermitian.eq,d.inv.isHermitian.eq,
    sub_mul,e,sub_mul,one_mul,mul_sub,mul_sub,g,sub_mul,one_mul,
    Matrix.mul_assoc D⁻¹ C C⁻¹,f,mul_one] at p
  convert p using 1
  abel

theorem trace_positive (c : C.PosSemidef) (h : H.PosSemidef) :
    0 ≤ (C * H).trace := by
  let B := CFC.sqrt H
  have b : B.PosSemidef := (CFC.sqrt_nonneg H).posSemidef
  have bb : B * B = H := by simpa only [B,pow_two] using CFC.sq_sqrt H h.nonneg
  have p := (c.mul_mul_conjTranspose_same B).trace_nonneg
  rw [b.isHermitian.eq,trace_mul_cycle,bb,trace_mul_comm] at p
  exact p

/-- With D the diagonal of C, tr(D⁻¹H) is the sum of singleton gains.
An upper spectral bound on the normalized C gives the required Loewner hypothesis. -/
theorem ratio (c : C.PosDef) (d : D.PosDef) (h : H.PosSemidef)
    {L : ℝ} (hl : 0 < L) (upper : (L • D - C).PosSemidef) :
    (1/L) * (D⁻¹ * H).trace ≤ (C⁻¹ * H).trace := by
  have t := trace_positive (reverse c (d.smul hl) upper) h
  have e : (L • D)⁻¹ = L⁻¹ • D⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_assoc,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hl.ne',one_smul]
    exact nonsing_inv_mul _ (ne_of_gt d.det_pos).isUnit
  rw [e,sub_mul,trace_sub,smul_mul_assoc,trace_smul,smul_eq_mul] at t
  rw [one_div]
  exact sub_nonneg.mp t

/-- Restrict the upper spectral comparison to any principal submatrix. -/
theorem restrict_upper {L : ℝ} {R B : Matrix ι ι ℝ}
    (e : C = B * R * Bᴴ) (d : D = B * Bᴴ) (hu : (L • (1 : Matrix ι ι ℝ) - R).PosSemidef)
    {J : Type} (f : J → ι) :
    (L • D.submatrix f f - C.submatrix f f).PosSemidef := by
  have w := hu.mul_mul_conjTranspose_same B
  rw [mul_sub,sub_mul,Matrix.mul_smul,mul_one,smul_mul_assoc,← d,← e] at w
  exact w.submatrix f

end WeaklyModularCurvature.Spectral
