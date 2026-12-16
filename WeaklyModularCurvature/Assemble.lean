import WeaklyModularCurvature.RealizeTile
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix
set_option maxHeartbeats 1800000
variable {q N n d : ℕ} {c h β r U g p w : ℝ} {B D : ℕ → ℝ}

lemma prefix_witness (hq : 0 < q) (hp : 0 ≤ p) (hw : 0 < w) (pw : p ≤ w)
    (hz : 0 ≤ 1-q*(r-c)*p) (hz1 : 1-q*(r-c)*p ≤ 1)
    (cap : ∑ i : Fin N, p*(1-q*(r-c)*p)^i.val ≤ n*w)
    (small : ∀ S : Finset (Fin N), S.card ≤ n →
      ∃ F, Copy (Q q N) (O q N) g h c β p w 0 q r (sel S) F) :
    ∃ F, Valid F g h c β ∧ F (O q N) = 1 ∧ Path F (Q q N) q N ∧
      F (runA (Q q N) N) = q*r*∑ i ∈ range N, p*(1-q*(r-c)*p)^i ∧
      mean F (runA (Q q N) N) (O q N) ≤ p*(1-q*(r-c)*p)^N := by
  let z := 1-q*(r-c)*p
  let x := fun i : Fin N => p*z^i.val/w
  have lot : Lottery n x := by
    apply lottery
    · intro i
      exact ⟨div_nonneg (mul_nonneg hp (pow_nonneg hz _)) hw.le,
        (div_le_one hw).mpr ((mul_le_of_le_one_right hp
          (pow_le_one₀ hz hz1)).trans pw)⟩
    · unfold x
      rw [← sum_div,div_le_iff₀ hw]
      exact cap
  obtain ⟨F,f⟩ := combine small x lot
  have pr (i : ℕ) (hi : i < N) : price w 0 x i = p*z^i := by
    rw [price,dif_pos hi]; unfold x; field_simp
  have ps (i : ℕ) (hi : i ≤ N) :
      ∑ j ∈ range i, price w 0 x j = ∑ j ∈ range i, p*z^j :=
    sum_congr rfl (fun j hj => pr j ((mem_range.mp hj).trans_le hi))
  let K := runA (Q q N) N ∪ O q N
  let H := fun A => F (A ∩ K)
  have e (i) (hi : i ≤ N) (a) : gain H (runA (Q q N) i) a =
      if a ∈ K then gain F (runA (Q q N) i) a else 0 := by
    let A := runA (Q q N) i
    have sub : A ⊆ K := by
      intro b hb
      obtain ⟨j,t,l,rfl⟩ := (trace i b).mp hb
      exact mem_union_left _ ((trace N _).mpr ⟨j,t,j.isLt,rfl⟩)
    by_cases ha : a ∈ K
    · have eq : insert a A ∩ K = insert a A := inter_eq_left.mpr (insert_subset ha sub)
      change H (insert a A)-H A = _
      rw [if_pos ha]; unfold H; rw [eq,inter_eq_left.mpr sub]; rfl
    · have eq : insert a A ∩ K = A := by ext; simp; grind
      change H (insert a A)-H A = _
      rw [if_neg ha]; unfold H; rw [eq,inter_eq_left.mpr sub,sub_self]
  have ub (i) (hi : i ≤ N) (a) (ha : a ∈ O q N) :
      gain H (runA (Q q N) i) a ≤ p*z^i := by
    rw [e i hi,if_pos (show a ∈ K from mem_union_right _ ha)]
    have u := f.comp i hi a ha
    rw [ps i hi] at u
    exact u.trans_eq (congrArg (fun v => p*v) (telescope (q*(r-c)) p i))
  refine ⟨H,restrict f.valid K,?_,⟨Q_card,prior_dis,?_⟩,?_,?_⟩
  · unfold H K; rw [inter_eq_left.mpr subset_union_right,f.goal]
  · intro i hi a ha b hb _
    obtain ⟨t,et⟩ := (Q_mem hi a).mp ha
    have ak : a ∈ K := mem_union_left _ ((trace N _).mpr ⟨⟨i,hi⟩,t,hi,et⟩)
    rw [e i hi.le a,if_pos ak,f.hit i hi.le a ha,pr i hi]
    by_cases bo : b ∈ O q N
    · exact ub i hi.le b bo
    rw [e i hi.le b]
    split
    next bk =>
      obtain ⟨j,s,l,rfl⟩ := (trace N b).mp ((mem_union.mp bk).resolve_right bo)
      have ij : i ≤ j.val := le_of_not_gt (fun u => hb ((trace i _).mpr ⟨j,s,u,rfl⟩))
      exact (f.later i j.val ij l.le _ ((Q_mem l _).mpr ⟨s,rfl⟩)).trans ((pr _ l).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz1 ij) hp))
    exact mul_nonneg hp (pow_nonneg hz _)
  · have cost := f.cost
    rw [runA_succ,show Q q N N = ∅ by simp [Q],union_empty,sum_range_succ,
      price,dif_neg (lt_irrefl N),add_zero,ps N le_rfl] at cost
    unfold H K; rw [inter_eq_left.mpr subset_union_left]; exact cost
  · unfold mean
    rw [sdiff_eq_self_of_disjoint (noO N).symm]
    have pos : (0:ℝ) < (O q N).card := by rw [O_card]; positivity
    rw [div_le_iff₀ pos,mul_comm (p*_)]
    simpa using (sum_le_sum (s := O q N) (ub N le_rfl))
end WeaklyModularCurvature.Triples
