import WeaklyModularCurvature.Stencil
noncomputable section
namespace WeaklyModularCurvature.Triples.Box
open Finset
set_option maxHeartbeats 1600000
structure Point (m : Box) where
  s : ℝ
  t : ℝ
  s0 : 0 ≤ s
  s1 : s ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1
  pos : 0 < (m.den:ℝ)

variable {m : Box}
namespace Point
variable (p : Point m)
def C := blend p.s (m.a:ℝ) m.b / 21000
def H := blend p.t (m.e:ℝ) m.f / 21000
def val : Vec →+ ℝ where
  toFun x := blend p.s (blend p.t (x 0) (x 1)) (blend p.t (x 2) (x 3)) / m.den
  map_zero' := by simp [blend]
  map_add' x y := by simp only [Pi.add_apply,Int.cast_add,blend]; ring

lemma vm (x : Vec) : p.val x =
    blend p.s (blend p.t (x 0) (x 1)) (blend p.t (x 2) (x 3)) / m.den := rfl

lemma twoline (t a b x y z w : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : a*x ≤ b*y) (k : a*z ≤ b*w) : a*blend t x z ≤ b*blend t y w := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t1),mul_le_mul_of_nonneg_left k t0]

lemma linear {a b : ℤ} {x y : Vec} (h : lin a b x y = true) :
    (a:ℝ)*p.val x ≤ b*p.val y := by
  simp only [lin,test,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [vm,vm,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p.pos.le
  apply twoline _ _ _ _ _ _ _ p.s0 p.s1
  · apply twoline _ _ _ _ _ _ _ p.t0 p.t1
    · exact_mod_cast h.1.1.1
    · exact_mod_cast h.1.1.2
  apply twoline _ _ _ _ _ _ _ p.t0 p.t1
  · exact_mod_cast h.1.2
  · exact_mod_cast h.2

lemma quadle {a b : ℤ} {x y : Vec} {i j : Fin 4} (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : quad a b x y i j = true) :
    blend t a b * blend t (x i) (x j) ≤ 21000 * blend t (y i) (y j) := by
  simp only [quad,Bool.and_eq_true,decide_eq_true_eq] at h
  have u : (a:ℝ)*x i ≤ 21000*y i := by exact_mod_cast h.1.1
  have v : (b:ℝ)*x j ≤ 21000*y j := by exact_mod_cast h.1.2
  have w : (b:ℝ)*x i + a*x j ≤ 21000*((y i:ℝ)+y j) := by exact_mod_cast h.2
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left v (sq_nonneg t),
    mul_le_mul_of_nonneg_left w (mul_nonneg t0 (sub_nonneg.mpr t1))]

lemma c_le {x y : Vec} (h : m.left x y = true) : p.C*p.val x ≤ p.val y := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have u := twoline _ _ _ _ _ _ _ p.t0 p.t1
    (quadle p.s p.s0 p.s1 l) (quadle p.s p.s0 p.s1 r)
  have pd := p.pos
  rw [C,vm,vm]; field_simp
  unfold blend at *
  linarith only [u]

lemma h_le {x y : Vec} (h : m.right x y = true) : p.H*p.val x ≤ p.val y := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have u := twoline _ _ _ _ _ _ _ p.s0 p.s1
    (quadle p.t p.t0 p.t1 l) (quadle p.t p.t0 p.t1 r)
  have pd := p.pos
  rw [H,vm,vm]; field_simp
  linarith only [u]

lemma compare {x y : Vec} (h : m.slopeTest x y = true) :
    cmp p.C ((m.k:ℝ)/21000) (p.val x) (p.val y) := by
  simp only [slopeTest,Bool.and_eq_true] at h
  have a := p.linear h.1.1
  have b := p.linear h.2
  norm_num at a b
  exact ⟨a,p.c_le h.1.2,by linarith⟩

lemma ratio {x y : Vec} (h : m.ratioTest x y = true) : ratios p.H (p.val x) (p.val y) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨by simpa using p.linear l,p.h_le r⟩

lemma msum (d n x y : ℕ) (v : ℕ → Vec) :
    p.val (tot d n x y v) = mass d n x y (fun x => p.val (v x)) := by
  have e : tot d n x y v = ∑ i ∈ range n,
      ((coord d n y i:ℤ)-coord d n x i) • diff d n x i v := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,tot]
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rw [e,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_zsmul, diff, map_sub,zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
end Point
end WeaklyModularCurvature.Triples.Box
