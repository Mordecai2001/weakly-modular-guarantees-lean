import WeaklyModularCurvature.JointTight
import WeaklyModularCurvature.Joint

/-! # Orbit reduction and completion of a disjoint prefix
Linear rows may encode equality as two inequalities. The orbit theorem
does not assume that the input table is constant on classes.
-/
noncomputable section
open Finset
namespace WeaklyModularCurvature
namespace Orbit

variable {I J G C : Type} [Fintype J] [Group G] [Fintype G]

def feasible (A : I → J → ℝ) (b : I → ℝ) (f : J → ℝ) : Prop :=
  ∀ i, ∑ j, A i j * f j ≤ b i

/-- One variable per count vector suffices when within-class permutations
preserve the linear constraints and act transitively on each count fiber. -/
theorem counts_iff (A : I → J → ℝ) (b : I → ℝ) (act : G → J → J) (key : J → C)
    (mul : ∀ u v j, act (u*v) j = act u (act v j))
    (fiber : ∀ j k, key j = key k → ∃ u, act u j = k)
    (stable : ∀ f, feasible A b f → ∀ u, feasible A b (fun j => f (act u j))) :
    (∃ f, feasible A b f) ↔ (∃ t : C → ℝ, feasible A b (fun j => t (key j))) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let m := fun j => (∑ u : G, f (act u j)) / (Fintype.card G : ℝ)
    have hpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    have hm : feasible A b m := by
      intro i
      dsimp [m]
      simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm,div_le_iff₀ hpos]
      have h := sum_le_sum (s := (univ : Finset G)) (fun u _ => stable f hf u i)
      simpa [nsmul_eq_mul,mul_comm] using h
    have const : ∀ j k, key j = key k → m j = m k := by
      intro j k he
      obtain ⟨v,rfl⟩ := fiber j k he
      dsimp [m]
      simp_rw [← mul]
      congr 1
      exact (Equiv.sum_comp (Equiv.mulRight v) (fun u => f (act u j))).symm
    let t := fun c => if h : ∃ j, key j = c then m (Classical.choose h) else 0
    have hkey : ∀ j, t (key j) = m j := by
      intro j
      have h : ∃ k, key k = key j := ⟨j,rfl⟩
      unfold t
      rw [dite_eq_left h]
      exact const _ _ (Classical.choose_spec h)
    refine ⟨t,?_⟩
    simp_rw [hkey]
    exact hm
  · rintro ⟨t,ht⟩
    exact ⟨_,ht⟩

/-- Equal selected and unselected counts in every class yield a
class-preserving permutation carrying one labeled set to the other. -/
theorem equal_counts_perm {V K : Type} [Fintype V] [DecidableEq V] (color : V → K)
    (S T : Finset V)
    (counts : ∀ k : K × Bool,
      Nat.card {a : V // (color a, decide (a ∈ S)) = k} =
      Nat.card {a : V // (color a, decide (a ∈ T)) = k}) :
    ∃ σ : Equiv.Perm V, (∀ a, color (σ a) = color a) ∧ S.map σ.toEmbedding = T := by
  classical
  let f := fun a => (color a, decide (a ∈ S))
  let g := fun a => (color a, decide (a ∈ T))
  let e : ∀ k, {a // f a = k} ≃ {a // g a = k} :=
    fun k => Fintype.equivOfCardEq (by
      have c := counts k
      simp only [Nat.card_eq_fintype_card] at c
      exact c)
  let σ := Equiv.ofFiberEquiv e
  have h : ∀ a, (color (σ a),decide (σ a ∈ T)) = (color a,decide (a ∈ S)) :=
    Equiv.ofFiberEquiv_map e
  refine ⟨σ,fun a => congrArg Prod.fst (h a),?_⟩
  ext a
  obtain ⟨j,rfl⟩ := σ.surjective a
  have eq : decide (σ j ∈ T) = decide (j ∈ S) := congrArg Prod.snd (h j)
  have he : σ j ∈ T ↔ j ∈ S := by
    constructor
    · intro h
      by_contra hn
      simp [h,hn] at eq
    · intro h
      by_contra hn
      simp [h,hn] at eq
  simpa [Finset.mem_map] using he.symm

end Orbit

namespace Completion
open JT
variable {V : Type} [DecidableEq V] {g r c β : ℝ}

structure Valid (F : Finset V → ℝ) (g r c β : ℝ) : Prop where
  zero : F ∅ = 0
  mono : ∀ S T, S ⊆ T → F S ≤ F T
  lo : WeaklyDRSupermodular F c
  hi : WeaklyDRSubmodular F (1-β)
  gamma : ∀ S T, Disjoint S T → g*(F (S∪T)-F S) ≤ ∑ a ∈ T, gain F S a
  eta : SupermodRatioAll F r

lemma join {F G : Finset V → ℝ} (hf : Valid F g r c β) (hg : Valid G g r c β)
    (p : ℝ) (hp : 0 ≤ p) : Valid (fun S => F S + p*G S) g r c β := by
  have e : ∀ S a, gain (fun S => F S + p*G S) S a = gain F S a + p*gain G S a := by
    intros; unfold gain; ring
  constructor
  · simp [hf.zero,hg.zero]
  · intro S T h; exact add_le_add (hf.mono S T h) (mul_le_mul_of_nonneg_left (hg.mono S T h) hp)
  · intro S T j h hj
    rw [e,e]; linarith only [hf.lo S T j h hj,mul_le_mul_of_nonneg_left (hg.lo S T j h hj) hp]
  · intro S T j h hj
    rw [e,e]; linarith only [hf.hi S T j h hj,mul_le_mul_of_nonneg_left (hg.hi S T j h hj) hp]
  · intro S T h
    simp only [e,sum_add_distrib,← mul_sum]
    linarith only [hf.gamma S T h,mul_le_mul_of_nonneg_left (hg.gamma S T h) hp]
  · intro S T h
    simp only [e,sum_add_distrib,← mul_sum]
    linarith only [hf.eta S T h,mul_le_mul_of_nonneg_left (hg.eta S T h) hp]

lemma last_block (B : Finset V) (b : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hbr : b ≤ r)
    (hr : r ≤ 1) (hg : g ≤ 1) (hb : 0 ≤ β)
    (full : b*B.card+(1-b) = r*B.card) : Valid (block B b) g r c β := by
  have hp := hc.trans hcb
  have h1 := hbr.trans hr
  have dr : WeaklyDRSubmodular (block B b) 1 := by
    intro S T a h ha
    rw [one_mul]; exact block_dr B h1 h ha
  constructor
  · simp [block,shape,cnt]
  · exact fun _ _ h => block_mono B hp h1 h
  · intro S T a h ha
    rw [block_gain _ _ _ _ ha,block_gain _ _ _ _ (fun e => ha (h e)),
      cnt_gain _ _ _ ha,cnt_gain _ _ _ (fun e => ha (h e))]
    have ht : c ≤ step b (cnt B T) := by unfold step; split <;> linarith
    have hs : step b (cnt B S) ≤ 1 := by unfold step; split <;> linarith
    split <;> simp <;> linarith [mul_le_of_le_one_right hc hs]
  · intro S T a h ha
    have m : 0 ≤ gain (block B b) T a :=
      sub_nonneg.mpr (block_mono B hp h1 (subset_insert a T))
    linarith [block_dr B h1 h ha,mul_nonneg hb m]
  · intro S T h
    have m := sub_nonneg.mpr (block_mono B hp h1 (subset_union_left (s₁ := S) (s₂ := T)))
    linarith [submodRatio_of_DR _ 1 dr T.card S T h le_rfl,mul_le_of_le_one_left m hg]
  exact block_ratio B b r hp hr hbr full

/-- Complete the labeled lift of a prefix table using one independent block.
The old function has zero marginal on unused labels of the last block.
The earlier batches already attain their target values. -/
theorem extend (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q n : ℕ) (b : ℝ) (p : ℕ → ℝ)
    (hf : Valid F g r c β) (hc : 0 ≤ c) (hcb : c ≤ b) (hbr : b ≤ r)
    (hr : r ≤ 1) (hg : g ≤ 1) (hb : 0 ≤ β)
    (full : b*q+(1-b) = r*q) (hq : 0 < q)
    (hg0 : 0 < g) (size : (Q n).card = q) (fresh : Disjoint O (Q n))
    (disj : ∀ i ≤ n, Disjoint (runA Q i) (Q n))
    (sep : ∀ i < n, Disjoint (Q i) (Q n))
    (unused : ∀ i ≤ n, ∀ j ∈ Q n, gain F (runA Q i) j = 0)
    (upper : ∀ i ≤ n, ∀ j, j ∉ runA Q i → gain F (runA Q i) j ≤ p i)
    (hit : ∀ i < n, ∀ j ∈ Q i, gain F (runA Q i) j = p i)
    (prior : ∀ i < n, Disjoint (Q i) (runA Q i))
    (w : 0 ≤ p n) (last : ∀ i ≤ n, p n ≤ p i) :
    ∃ G : Finset V → ℝ, Valid G g r c β ∧ G O = F O ∧
    (∀ i ≤ n, G (runA Q i) = F (runA Q i)) ∧
    G (runA Q (n+1)) = F (runA Q n) + p n * (r*q) ∧
    (∀ i ≤ n, ∀ a ∈ Q i, ∀ j, j ∉ runA Q i → j ∉ Q i →
      gain G (runA Q i) j ≤ gain G (runA Q i) a) := by
  let G := fun S => F S + p n * block (Q n) b S
  have away : ∀ S, Disjoint S (Q n) → G S = F S := by
    intro S h; simp [G,block,shape,cnt_empty _ _ h]
  have gm : ∀ i ≤ n, ∀ j, j ∉ runA Q i → gain G (runA Q i) j =
      if j ∈ Q n then p n else gain F (runA Q i) j := by
    intro i hi j hj
    have eq : gain G (runA Q i) j = gain F (runA Q i) j +
        p n * gain (block (Q n) b) (runA Q i) j := by unfold gain G; ring
    rw [eq,block_gain _ _ _ _ hj,cnt_gain _ _ _ hj,cnt_empty _ _ (disj i hi)]
    split
    next h => simp [unused i hi j h,step]
    next => simp
  refine ⟨G,join hf (last_block _ b hc hcb hbr hr hg hb (by rw [size];exact full)) _ w,
    away O fresh,fun i hi => away _ (disj i hi),?_,?_⟩
  · have he : F (runA Q n ∪ Q n) = F (runA Q n) := by
      have e := hf.gamma (runA Q n) (Q n) (disj n le_rfl)
      rw [sum_eq_zero (fun j hj => unused n le_rfl j hj)] at e
      exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right e hg0))
        (hf.mono _ _ subset_union_left)
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    unfold G
    rw [runA_succ,he,block,cnt_full _ _ subset_union_right,size,shape,ite_eq_right hq',full]
  · intro i hi a ha j hj _
    have e : gain G (runA Q i) a = p i := by
      rcases hi.eq_or_lt with e|e
      · subst i; rw [gm n le_rfl a (disjoint_right.mp (disj n le_rfl) ha),ite_eq_left ha]
      rw [gm i hi a (disjoint_left.mp (prior i e) ha),
        ite_eq_right (disjoint_left.mp (sep i e) ha),hit i e a ha]
    rw [e,gm i hi j hj]
    split
    · exact last i hi
    exact upper i hi j hj

end Completion
end WeaklyModularCurvature
