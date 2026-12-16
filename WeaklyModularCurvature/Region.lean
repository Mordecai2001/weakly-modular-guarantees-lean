import WeaklyModularCurvature.Local
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset
set_option maxHeartbeats 1600000

lemma power_floor (n : ℕ) (x b : ℝ) (lo : 0 ≤ x) (hi : x ≤ b) (hb : b ≤ 1)
    (hn : 1 ≤ n) :
    (1-b/128)^128 ≤ (1-x/(n+1:ℝ))^n := by
  let z := 1-x/(n+1:ℝ)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < z := by unfold z; rw [sub_pos,div_lt_one (by positivity)]; linarith
  have v := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at v
  have l : (n:ℝ)*(z⁻¹-1) ≤ x := by
    have eq : ((n:ℝ)+1)*z = n+1-x := by unfold z; field_simp
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc,sub_mul,inv_mul_cancel₀ pos.ne',one_mul]
    have aux : x*(1-z) ≤ 1-z :=
      mul_le_of_le_one_left (by unfold z; linarith [show 0 ≤ x/((n:ℝ)+1) by positivity]) (hi.trans hb)
    linarith
  have a := pow_le_pow_left₀ (show 0 ≤ 1-b/128 by linarith)
    (show 1-b/128 ≤ Real.exp (-b/128) by linarith [Real.add_one_le_exp (-b/128)]) 128
  apply a.trans
  rw [← Real.exp_nat_mul,← Real.exp_log (pow_pos pos n),Real.log_pow,Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) n)]

def rectangles (c h : ℝ) : Prop :=
  (2/5 ≤ c ∧ c ≤ 1/2 ∧ 3/4 ≤ h ∧ h ≤ 4/5) ∨
  (1/2 ≤ c ∧ c ≤ 11/20 ∧ 31/40 ≤ h ∧ h ≤ 4/5) ∨
  (2/5 ≤ c ∧ c ≤ 3/5 ∧ 4/5 ≤ h ∧ h ≤ 29/35)

/-- For two or more items, either use the clipped theorem or one of
the three checked rectangles. -/
theorem region_cases (n q : ℕ) (G c h r : ℝ)
    (hq : 2 ≤ q) (hg : 0 ≤ G) (gu : G ≤ 4/5)
    (cl : 2/5 ≤ c) (cu : c ≤ 1) (hu : h ≤ 29/35)
    (eq : r = max h (c+(1-c)/q)) :
    r ≤ (1-G*(r-c)/(n+1:ℝ))^n ∨ (r=h ∧ rectangles c h ∧ 0 < r-c ∧ r-c ≤ 3/7) := by
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  have top : c+(1-c)/q ≤ (1+c)/2 := by
    have d := (div_le_iff₀ qp).mpr (show 1-c ≤ (1-c)/2*q by nlinarith)
    linarith
  have rc : c ≤ r := by rw [eq]; exact le_max_of_le_right (le_add_of_nonneg_right (by
    exact div_nonneg (by linarith) qp.le))
  have ru : r ≤ 1 := by rw [eq]; exact max_le (by linarith) (by linarith)
  have x := mul_nonneg hg (sub_nonneg.mpr rc)
  have up := mul_le_mul_of_nonneg_right gu (sub_nonneg.mpr rc)
  by_cases e : n = 0
  · left; simpa [e] using ru
  have hn : 1 ≤ n := by omega
  by_cases le : r ≤ (1-G*(r-c)/(n+1:ℝ))^n
  · exact .inl le
  have gt := lt_of_not_ge le
  have lb : 1-G*(r-c) ≤ (1-G*(r-c)/(n+1:ℝ))^n := by
    have b := one_add_mul_le_pow (show -2 ≤ -(G*(r-c)/(n+1:ℝ)) by
      rw [le_neg]; apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]) n
    simp only [sub_eq_add_neg (1:ℝ)]
    apply le_trans _ b
    have y : (n:ℝ)*(G*(r-c)/(n+1:ℝ)) ≤ G*(r-c) := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
    linarith
  have same : r = h := by
    rcases max_choice h (c+(1-c)/q) with a|a
    · exact eq.trans a
    linarith [eq.trans a]
  right
  refine ⟨same,?_,by linarith,by linarith⟩
  have bound (b : ℝ) (hi : G*(r-c) ≤ b) (b1 : b ≤ 1) :
      (1-b/128)^128 < r := (power_floor n _ b x hi b1 hn).trans_lt gt
  by_cases h0 : h ≤ 4/5
  · by_cases c0 : c ≤ 1/2
    · by_cases hh : 3/4 ≤ h
      · exact .inl ⟨cl,c0,hh,h0⟩
      have f := bound (7/25) (by linarith) (by norm_num)
      exact .inl ⟨cl,c0,by norm_num at f; linarith,h0⟩
    by_cases c1 : c ≤ 11/20
    · by_cases hh : 31/40 ≤ h
      · exact .inr (.inl ⟨by linarith,c1,hh,h0⟩)
      have f := bound (11/50) (by linarith) (by norm_num)
      exact .inr (.inl ⟨by linarith,c1,by norm_num at f; linarith,h0⟩)
    have f := bound (1/5) (by linarith) (by norm_num)
    norm_num at f; linarith
  have c0 : c ≤ 3/5 := by
    by_contra a
    have f := bound (32/175) (by linarith) (by norm_num)
    norm_num at f; linarith
  exact .inr (.inr ⟨cl,c0,by linarith,hu⟩)

def load (n : ℕ) (G δ : ℝ) :=
  (G/((n:ℝ)+1))*∑ i ∈ range n, (1-G*δ/((n:ℝ)+1))^i

lemma consumption (n : ℕ) (G δ : ℝ) :
    δ*load n G δ = 1-(1-G*δ/((n:ℝ)+1))^n := by
  let z := 1-G*δ/((n:ℝ)+1)
  have a := mul_geom_sum z n
  rw [load,← mul_assoc,show δ*(G/((n:ℝ)+1)) = -(z-1) by unfold z; ring]
  change -(z-1)*(∑ i ∈ range n, z^i) = 1-z^n
  linarith

lemma four_load (G δ : ℝ) (g : 0 ≤ G) (gu : G ≤ 4/5) (d : 0 < δ) (du : δ ≤ 3/5) :
    load 3 G δ ≤ 3/5-3*δ/25+δ^2/125 := by
  apply le_of_mul_le_mul_left _ d
  rw [consumption]
  push_cast
  have a := pow_le_pow_left₀ (show 0 ≤ 1-δ/5 by linarith)
    (show 1-δ/5 ≤ 1-G*δ/(3+1) by nlinarith) 3
  linarith

theorem single_limit (n : ℕ) (G a : ℝ) (g : 0 ≤ G) (gu : G ≤ 4/5)
    (ha : 0 ≤ a) (hu : a ≤ 3/5) (hn : 4 ≤ n) :
    a*load n G a ≤ (3/5)*(225/353) := by
  rw [consumption]
  have u := power_floor n (G*a) (12/25) (by positivity) (by nlinarith) (by norm_num) (by omega)
  norm_num at u
  linarith
end WeaklyModularCurvature.Triples
