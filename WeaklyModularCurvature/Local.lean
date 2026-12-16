import Mathlib

/-! # Deterministic local rows, interpolation, and the uniform capacities -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Triples

def blend (s a b : ℝ) := (1-s)*a+s*b

lemma blend_nn {s a b : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blend s a b := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg s0 hb)

/-- Any change of the comparator count and any simultaneous increment of
the block counts. B and D are the two endpoint tables, C = B-D.
x and y are C before and after, u and v are the two starting sums.
P and H are the comparator singleton sum and the actual increment. -/
theorem mixed (s x y U b d u v P H g h : ℝ)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (xy : x ≤ y) (yu : y ≤ U)
    (p0 : 0 ≤ P) (ph : P ≤ H) (ps : P ≤ 1-s) (gh : g*H ≤ P)
    (gb : g*b ≤ u) (gd : g*d ≤ v) (hb : h*u ≤ b) (hd : h*v ≤ d)
    (joint : 0 ≤ b-h*u+(1-h)*U-y+h*x) :
    g*(blend s b d+(U-y)*H) ≤ blend s u v+(U-x)*P ∧
    h*(blend s u v+(U-x)*P) ≤ blend s b d+(U-y)*H := by
  constructor
  · unfold blend
    linarith only [mul_le_mul_of_nonneg_left gb (sub_nonneg.mpr s1),
      mul_le_mul_of_nonneg_left gd s0, mul_le_mul_of_nonneg_left gh (sub_nonneg.mpr yu),
      mul_le_mul_of_nonneg_right (sub_le_sub_left xy U) p0]
  · unfold blend
    linarith only [mul_nonneg p0 joint,
      mul_nonneg (sub_nonneg.mpr ps) (sub_nonneg.mpr hb),
      mul_nonneg s0 (sub_nonneg.mpr hd),mul_le_mul_of_nonneg_left ph (sub_nonneg.mpr yu)]

/-- Interpolation on the nested triangle 0 ≤ s ≤ t ≤ 1. Apply once for
each direction of curvature, absorbing the scalar in the relevant slopes. -/
theorem triangle (s t a b c d : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (ac : a ≤ c) (ad : a ≤ d) (bd : b ≤ d) :
    blend s a b ≤ blend t c d := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left ad (sub_nonneg.mpr hst),mul_le_mul_of_nonneg_left bd hs]

/-- Nine groups of products of four bilinear corner weights.
The off-diagonal pairs are added before testing sign. -/
theorem corners (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (v : Fin 4 → Fin 4 → ℝ)
    (a : 0 ≤ v 0 0) (b : 0 ≤ v 0 1+v 1 0) (c : 0 ≤ v 1 1)
    (d : 0 ≤ v 0 2+v 2 0) (e : 0 ≤ v 0 3+v 3 0+v 1 2+v 2 1)
    (f : 0 ≤ v 1 3+v 3 1) (g : 0 ≤ v 2 2) (h : 0 ≤ v 2 3+v 3 2)
    (i : 0 ≤ v 3 3) :
    let w : Fin 4 → ℝ := fun j => if j = 0 then (1-s)*(1-t) else if j = 1 then (1-s)*t else if j = 2 then s*(1-t) else s*t
    0 ≤ ∑ j, ∑ k, w j * w k * v j k := by
  norm_num [Fin.sum_univ_four]
  have sn := sub_nonneg.mpr hs'
  have tn := sub_nonneg.mpr ht'
  have u : 0 ≤ (1-s)^2 * ((1-t)^2*v 0 0+(1-t)*t*(v 0 1+v 1 0)+t^2*v 1 1) +
      (1-s)*s*((1-t)^2*(v 0 2+v 2 0)+(1-t)*t*(v 0 3+v 3 0+v 1 2+v 2 1)+t^2*(v 1 3+v 3 1)) +
      s^2*((1-t)^2*v 2 2+(1-t)*t*(v 2 3+v 3 2)+t^2*v 3 3) := by positivity
  convert u using 1
  ring

/-- Reflecting the finite sum in its middle gives the required capacity
without using the exponential comparison. -/
theorem long_capacity (n : ℕ) (G δ z : ℝ)
    (hg : 0 ≤ G) (hg' : G ≤ 4/5) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (step : ((n:ℝ)+1)*(1-z) = G*δ) :
    (5/4+δ/2)*((G/((n:ℝ)+1))*∑ i ∈ range n, z^i) ≤ 1 := by
  have h : ∑ i ∈ range (n+1), (z^i + z^(n+1-1-i)) ≤
      ∑ _i ∈ range (n+1), (1+z^n) := by
    apply sum_le_sum
    intro i hi
    have k := mem_range.mp hi
    have t := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz hz' (n := i)))
      (sub_nonneg.mpr (pow_le_one₀ hz hz' (n := n+1-1-i)))
    have e : z^i*z^(n+1-1-i)=z^n := by rw [← pow_add]; congr 1; omega
    linarith
  rw [sum_add_distrib,sum_range_reflect (fun i => z^i) (n+1),sum_range_succ,
      sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  have a : (1-z)*(∑ i ∈ range n, z^i) = 1-z^n := by
    linarith [mul_geom_sum z n]
  have b : 0 ≤ ∑ i ∈ range n, z^i := by positivity
  have hpow : 0 ≤ z^n := pow_nonneg hz _
  have t := congrArg (fun u => u*(∑ i ∈ range n, z^i)) step
  have u := congrArg (fun v => ((n:ℝ)+1)*v) a
  field_simp
  linarith [mul_le_mul_of_nonneg_right hg' b]

theorem short_capacity (δ : ℝ) (_hd : 0 ≤ δ) (hd' : δ ≤ 3/7) :
    ((5+δ)/3)*(3/5-3*δ/25+δ^2/125) ≤ 1 := by
  linarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 10-δ by linarith)]

/-- The first two rounds force z ≥ η. At the adverse corner this gives
the largest permissible upper endpoint of a uniform box. -/
theorem endpoint (h : ℝ) : h ≤ 1 - (4/5)*(h-2/5)/2 ↔ h ≤ 29/35 := by
  constructor <;> intro e <;> linarith

theorem one_scale (T T0 a b M h : ℝ) (st : T0 ≤ T) (cap : a*T ≤ (3/5)*T0)
    (slack : 0 ≤ b) (m : 0 ≤ M)
    (old : 0 ≤ h + T0*b - (3/5)*T0*M) :
    0 ≤ h + T*b - a*T*M := by
  linarith [mul_le_mul_of_nonneg_right st slack,mul_le_mul_of_nonneg_right cap m]

end WeaklyModularCurvature.Triples
