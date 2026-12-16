import WeaklyModularCurvature.First
import WeaklyModularCurvature.Classes

/-! # Coverage separation for ordinary greedy (Example 1) -/
noncomputable section
open Finset Filter Topology
namespace WeaklyModularCurvature.Blocks
variable {V : Type} [DecidableEq V] {k d : ℕ} (e : V)

/-- k disjoint blocks of size d and a transversal e. The transversal covers k
points, leaving d-1 additional points per selected block. -/
def cover (k d : ℕ) (S : Finset V) : ℝ :=
  if e ∈ S then k + ((d:ℝ)-1)*(S.card-1:ℝ) else (d:ℝ)*S.card

lemma marginal (k d : ℕ) (S : Finset V) (i : V) (hi : i ∉ S) :
    gain (cover e k d) S i = if i = e then (k:ℝ) - S.card
    else if e ∈ S then (d:ℝ)-1 else d := by
  by_cases h : i = e
  · subst i; simp [gain,cover,hi,card_insert_of_notMem]; ring
  by_cases a : e ∈ S <;> simp [gain,cover,h,Ne.symm h,a,hi,card_insert_of_notMem] <;> ring

lemma dr (k d : ℕ) : WeaklyDRSubmodular (cover e k d) 1 := by
  intro S T i st hi
  rw [one_mul,marginal e k d T i hi,marginal e k d S i (fun a => hi (st a))]
  have l : (S.card:ℝ) ≤ T.card := by exact_mod_cast card_le_card st
  by_cases h : i = e
  · simp [h]; linarith
  by_cases a : e ∈ S
  · simp [h,a,st a]
  split_ifs <;> first | contradiction | linarith

lemma total (k d : ℕ) {S T : Finset V} (st : Disjoint S T) :
    ∑ j ∈ T, gain (cover e k d) S j =
      cover e k d (S ∪ T) - cover e k d S + if e ∈ T then (T.card:ℝ)-1 else 0 := by
  have c := card_union_of_disjoint st
  by_cases h : e ∈ T
  · have u := disjoint_right.mp st h
    have l : ∑ j ∈ T.erase e, gain (cover e k d) S j = ∑ _j ∈ T.erase e, (d:ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ne,m⟩ := mem_erase.mp hj
      rw [marginal e k d _ _ (disjoint_right.mp st m)]
      simp [ne,u]
    have v : ((T.erase e).card:ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one h
    rw [← sum_erase_add _ _ h,l,marginal e k d S e u]
    simp [cover,h,u,c,← v]
    ring
  · have l : ∑ j ∈ T, gain (cover e k d) S j =
        ∑ _j ∈ T, if e ∈ S then (d:ℝ)-1 else d := by
      refine sum_congr rfl fun j hj => ?_
      rw [marginal e k d _ _ (disjoint_right.mp st hj), ite_eq_right (show j ≠ e by
        rintro rfl; contradiction)]
    rw [l]
    by_cases a : e ∈ S <;> simp [cover,h,a,c] <;> ring

variable [Fintype V] (nv : Fintype.card V = k+1) (hd : 1 ≤ d) (dk : d < k)
include nv hd in
theorem normalized : NormalizedMonotone (cover e k d) := by
  refine ⟨by simp [cover],fun S T sub => ?_⟩
  have s : (S.card:ℝ) ≤ T.card := by exact_mod_cast card_le_card sub
  have p : (1:ℝ) ≤ d := by exact_mod_cast hd
  by_cases a : e ∈ S
  · simp only [cover,ite_eq_left a,ite_eq_left (sub a)]
    gcongr
  by_cases b : e ∈ T
  · have ss : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by rintro rfl; contradiction⟩
    have l : (S.card:ℝ)+1 ≤ T.card := by exact_mod_cast card_lt_card ss
    have m : (T.card:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (card_le_univ T).trans_eq nv
    simp only [cover,ite_eq_right a,ite_eq_left b]
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr l)]
  simp only [cover,ite_eq_right a,ite_eq_right b]; gcongr

include nv hd in
theorem eta : SupermodRatio (cover e k d) (d/((d:ℝ)+1)) (Fintype.card V) := by
  intro S T st ct
  rw [total e _ _ st,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have p : (1:ℝ) ≤ d := by exact_mod_cast hd
  by_cases b : e ∈ T
  · have u := disjoint_right.mp st b
    have m : ((S ∪ T).card:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (card_le_univ _).trans_eq nv
    rw [card_union_of_disjoint st,Nat.cast_add] at m
    simp [cover,b,u,card_union_of_disjoint st]
    nlinarith
  rw [ite_eq_right b]
  nlinarith [(normalized e nv hd).2 S (S ∪ T) subset_union_left]

include nv hd dk in
theorem sharp (O : Finset V) (ho : O = univ.erase e) :
    NormalizedMonotone (cover e k d) ∧
    SubmodRatio (cover e k d) 1 (Fintype.card V) ∧ WeaklyDRSubmodular (cover e k d) 1 ∧
    IsGreatest {r | SupermodRatio (cover e k d) r (Fintype.card V)} (d/((d:ℝ)+1)) ∧
    O.card = k ∧ cover e k d O = (d:ℝ)*k ∧
    (∀ S, cover e k d S ≤ cover e k d O) ∧
    (∀ i, i ≠ e → gain (cover e k d) ∅ i < gain (cover e k d) ∅ e) ∧
    (∀ a : ℝ, (1-a)*gain (cover e k d) ∅ e ≤ gain (cover e k d) O e → 1 ≤ a) ∧
    (∀ S : Finset V, S.card = k → e ∈ S →
      cover e k d S = (d:ℝ)*k-d+1) := by
  have c : O.card = k := by simp [ho,card_erase_of_mem,nv]
  have u : e ∉ O := by simp [ho]
  have v : cover e k d O = (d:ℝ)*k := by simp [cover,u,c]
  have w : cover e k d univ = (d:ℝ)*k := by simp [cover,nv]; ring
  have m := normalized e nv hd
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨m,submodRatio_of_DR _ _ (dr e k d) _,dr e k d,⟨eta e nv hd,?_⟩,c,v,?_,?_,?_,?_⟩
  · intro r h
    have a := h ∅ univ (by simp) (card_le_univ _)
    rw [total e _ _ (by simp),empty_union,w,m.1] at a
    simp [nv] at a
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ kp
    nlinarith
  · intro S
    exact (m.2 _ _ (subset_univ S)).trans_eq (w.trans v.symm)
  · intro i hi
    simp [marginal,hi,dk]
  · intro a h
    rw [marginal e _ _ O e u,marginal e _ _ ∅ e (notMem_empty _)] at h
    simp [c] at h
    nlinarith
  · intro S s a
    simp [cover,a,s]; ring

def bian (n : ℕ) : ℝ := 1 - (1-1/(n:ℝ))^n
def frac (n : ℕ) : ℝ := 1 - 1/(n:ℝ)

theorem joint_sandwich (n : ℕ) (hn : 0 < n) :
    frac n ^ 2 ≤ firstY 1 0 (frac n) n n ∧ firstY 1 0 (frac n) n n ≤ 1 := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : (1:ℝ) ≤ n := by exact_mod_cast hn
  have x : 0 ≤ frac n := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by linarith))
  have y : frac n ≤ 1 := sub_le_self _ (by positivity)
  have lo (i : ℕ) : i * (frac n / n) * frac n ≤ firstY 1 0 (frac n) n i := by
    induction i with
    | zero => simp [firstY]
    | succ i ih =>
      rw [firstY_succ,Nat.cast_succ,add_mul,one_mul,add_mul]
      apply add_le_add ih
      apply mul_le_mul_of_nonneg_left _ (div_nonneg x p.le)
      simp [firstLine]
  have c : n * (frac n / n) = frac n := by field_simp
  have a := lo n
  have b := (firstY_bounds 1 0 (frac n) n zero_le_one le_rfl le_rfl x y n le_rfl).2.1
  rw [c] at a b
  exact ⟨by simpa [pow_two] using a,b.trans y⟩

theorem limits :
    Tendsto (fun n => frac n ^ 2 - bian n) atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun n => firstY 1 0 (frac n) n n - bian n) atTop (𝓝 (1 / Real.exp 1)) := by
  have u : Tendsto (fun n => frac n ^ 2) atTop (𝓝 1) := by
    simpa [frac] using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow 2
  have v : Tendsto bian atTop (𝓝 (1 - 1 / Real.exp 1)) := by
    unfold bian
    simpa only [Real.exp_neg,neg_div,← sub_eq_add_neg,one_div] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_one_add_div_pow_exp (-1))
  have z : Tendsto (fun n => firstY 1 0 (frac n) n n) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds
      (eventually_atTop.2 ⟨1,fun n h => (joint_sandwich n h).1⟩)
      (eventually_atTop.2 ⟨1,fun n h => (joint_sandwich n h).2⟩)
  exact ⟨by simpa using u.sub v,by simpa using z.sub v⟩

set_option maxHeartbeats 2000000 in
theorem comparisons :
    firstY 1 0 (7/8) 8 8 = 3199/4096 ∧ firstY 1 0 (4/5) 8 8 = 671/1000 ∧
    (4/5:ℝ)^2 < bian 8 ∧ bian 8 < 671/1000 ∧ bian 8 < (7/8:ℝ)^2 ∧
    (7/8:ℝ)^2 < 3199/4096 := by
  norm_num [firstY,firstLine,bian,max_def]

end WeaklyModularCurvature.Blocks
