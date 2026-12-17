import WeaklyModularCurvature.JointTight
import WeaklyModularCurvature.Joint

/-! # Global parameter inequalities and the last-block construction. -/

noncomputable section
open Finset
namespace WeaklyModularCurvature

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

end Completion
end WeaklyModularCurvature
