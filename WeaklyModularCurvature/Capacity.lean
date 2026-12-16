import WeaklyModularCurvature.Region
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset
set_option maxHeartbeats 1200000

def slots (n : ℕ) := if n = 1 then 1 else if n ≤ 3 then 2 else 3
def factor (n : ℕ) (δ : ℝ) := if n = 1 then (5:ℝ)/2 else
    if n ≤ 3 then (5+δ)/3 else 5/4+δ/2

lemma crude (n : ℕ) (G δ : ℝ) (g : 0 ≤ G) (gu : G ≤ 4/5) (d : 0 ≤ δ) (du : δ ≤ 3/5) :
    load n G δ ≤ (4/5)*(n:ℝ)/(n+1:ℝ) := by
  let z := 1-G*δ/(n+1:ℝ)
  have zl : 0 ≤ z := by
    unfold z; rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have zu : z ≤ 1 := sub_le_self _ (by positivity)
  have u : ∑ i ∈ range n, z^i ≤ (n:ℝ) := by
    simpa using sum_le_sum (s := range n) (fun i _ => pow_le_one₀ zl zu (n := i))
  exact (mul_le_mul (div_le_div_of_nonneg_right gu (by positivity)) u
    (by positivity) (by positivity)).trans_eq (by ring)

/-- Both capacities for every length in all three rectangles. -/
theorem two_capacity (n : ℕ) (G δ : ℝ) (hn : 1 ≤ n) (g : 0 ≤ G) (gu : G ≤ 4/5)
    (d : 0 < δ) (du : δ ≤ 3/7) :
    (slots n:ℝ)*G/(n+1:ℝ) ≤ 1/factor n δ ∧ load n G δ ≤ 1/factor n δ := by
  have u := crude n G δ g gu d.le (by linarith)
  by_cases a : n = 1
  · subst n; norm_num [slots,factor] at *; constructor <;> linarith
  by_cases b : n ≤ 3
  · have cap : (2:ℝ)*G/(n+1:ℝ) ≤ 8/15 := by
      have nn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      rw [div_le_iff₀ (by positivity)]; linarith
    have lim : 8/15 ≤ 1/((5+δ)/3) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    simp only [slots,factor,ite_eq_right a,ite_eq_left b,Nat.cast_ofNat]
    refine ⟨cap.trans lim,?_⟩
    rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
    · apply le_trans u; norm_num at lim ⊢; exact lim
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right (four_load G δ g gu d (by linarith))
      (by positivity)).trans (by rw [mul_comm]; exact short_capacity δ d.le du)
  simp only [slots,factor,ite_eq_right a,ite_eq_right b,Nat.cast_ofNat]
  have nn : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right gu d.le]
  · let z := 1-G*δ/(n+1:ℝ)
    have zl : 0 ≤ z := by
      unfold z; rw [sub_nonneg,div_le_iff₀ (by positivity)]; nlinarith
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact long_capacity n G δ z g gu zl (sub_le_self _ (by positivity))
      (by unfold z; field_simp <;> ring)

def singleT (n : ℕ) (β : ℝ) := if n = 1 then (2:ℝ)/5 else
  if n ≤ 3 then 808/1469 else if 7/20 ≤ β then 1485/2327 else 225/353

/-- Both capacities and the rescaling constraint for singleton blocks. -/
theorem one_capacity (n : ℕ) (G a β : ℝ) (hn : 1 ≤ n) (g : 0 ≤ G) (gu : G ≤ 4/5)
    (d : 0 ≤ a) (du : a ≤ 3/5) :
    ∃ T, (slots n:ℝ)*G/(n+1:ℝ) ≤ T ∧ load n G a ≤ T ∧
        singleT n β ≤ T ∧ T ≤ 1 ∧ a*T ≤ (3/5)*singleT n β := by
  have u := crude n G a g gu d du
  have l1 : load n G a ≤ 1 := u.trans ((div_le_iff₀ (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have t1 : singleT n β ≤ 1 := by unfold singleT; split_ifs <;> norm_num
  have cap : (slots n:ℝ)*G/(n+1:ℝ) ≤ singleT n β := by
    rw [div_le_iff₀ (by positivity)]
    unfold slots singleT
    split_ifs <;> push_cast <;>
      first | (subst n; norm_num; linarith) |
        (have nn : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
         linarith) |
        (have nn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
         linarith)
  refine ⟨max (singleT n β) (load n G a),cap.trans (le_max_left _ _),le_max_right _ _,
    le_max_left _ _,max_le t1 l1,?_⟩
  have t0 : 0 ≤ singleT n β := by unfold singleT; split_ifs <;> norm_num
  rw [mul_max_of_nonneg _ _ d]
  refine max_le (mul_le_mul_of_nonneg_right du t0) ?_
  by_cases small : n ≤ 2
  · apply le_trans (mul_le_mul_of_nonneg_left u d)
    interval_cases n <;> norm_num [singleT] <;> linarith
  by_cases four : n = 3
  · subst n
    rw [consumption]
    have p := pow_le_pow_left₀ (show (0:ℝ) ≤ 22/25 by norm_num)
      (show 22/25 ≤ 1-G*a/((↑(3:ℕ):ℝ)+1) by push_cast; nlinarith) 3
    norm_num [singleT] at *
    linarith
  have up := single_limit n G a g gu d du (by omega)
  simp only [singleT,ite_eq_right (show n ≠ 1 by omega),ite_eq_right (show ¬ n ≤ 3 by omega)]
  split <;> linarith
end WeaklyModularCurvature.Triples
