import WeaklyModularCurvature.Local
import WeaklyModularCurvature.Bounds

/-! Transferring the four tests to a function on labeled items.
B and D here are already divided by U. -/
namespace WeaklyModularCurvature.Triples
open Completion Finset
noncomputable section
variable {V : Type} [DecidableEq V]
abbrev Fn (V : Type) := Finset V → ℝ
def joint (B D H : Fn V) (S : Finset V) :=
  B S + (1-(B S-D S))*H S

structure Panel (B D H : Fn V) (g h c β : ℝ) : Prop where
  b : Valid B g h c β
  d : Valid D g h c β
  comp : Valid H g 1 1 β
  top : ∀ S, H S ≤ 1
  sep : ∀ S i, gain H S i = 0 ∨ (gain B S i = 0 ∧ gain D S i = 0)
  order : ∀ S T, S ⊆ T → B S-D S ≤ B T-D T
  cap : ∀ S, B S-D S ≤ 1-c
  cross : ∀ S T i, S ⊆ T → i ∉ T →
    c*gain B S i ≤ gain D T i ∧ (1-β)*gain D T i ≤ gain B S i
  mixed_row : ∀ S T, Disjoint S T →
    0 ≤ B (S∪T)-B S-h*(∑ i ∈ T, gain B S i)+(1-h)-
      (B (S∪T)-D (S∪T))+h*(B S-D S)

variable {B D H : Fn V} {g h c β : ℝ}
namespace Panel
variable (P : Panel B D H g h c β)
include P

lemma marginal (S : Finset V) (i) :
    gain (joint B D H) S i = blend (H S) (gain B S i) (gain D S i) +
      (1-(B S-D S))*gain H S i := by
  rcases P.sep S i with h|⟨b,d⟩
  · unfold gain at h
    unfold gain joint blend
    rw [sub_eq_zero.mp h]; ring
  · unfold gain at b d
    unfold gain joint blend
    rw [sub_eq_zero.mp b,sub_eq_zero.mp d]; ring

lemma low (S : Finset V) : 0 ≤ H S := by simpa [P.comp.zero] using P.comp.mono ∅ S (empty_subset _)
lemma bot (S : Finset V) : 0 ≤ B S-D S := by
  simpa [P.b.zero,P.d.zero] using P.order ∅ S (empty_subset _)

theorem valid (hc : 0 ≤ c) (hb : β ≤ 1) : Valid (joint B D H) g h c β := by
  have pos (S) : 0 ≤ 1-(B S-D S) := by linarith [P.cap S]
  have hmono (S T) (u : S ⊆ T) : joint B D H S ≤ joint B D H T := by
    have z := blend_nn (P.low S) (P.top S)
      (sub_nonneg.mpr (P.b.mono S T u)) (sub_nonneg.mpr (P.d.mono S T u))
    unfold blend at z
    unfold joint
    linarith only [z,mul_nonneg (pos T) (sub_nonneg.mpr (P.comp.mono S T u))]
  have ratios (S T) (d : Disjoint S T) :
      g*(joint B D H (S∪T)-joint B D H S) ≤ ∑ i ∈ T, gain (joint B D H) S i ∧
      h*(∑ i ∈ T, gain (joint B D H) S i) ≤ joint B D H (S∪T)-joint B D H S := by
    have p := P.comp.eta S T d
    rw [one_mul] at p
    have m := mixed (H S) (B S-D S) (B (S∪T)-D (S∪T)) 1 _ _ _ _ _ _ g h
      (P.low _) (P.top _) (P.order _ _ subset_union_left) (by linarith [P.cap (S∪T)])
      (sum_nonneg (fun i _ => gain_nonneg H P.comp.mono S i))
      p (p.trans (by linarith [P.top (S∪T)])) (P.comp.gamma S T d)
      (P.b.gamma S T d) (P.d.gamma S T d) (P.b.eta S T d) (P.d.eta S T d) (by simpa using P.mixed_row S T d)
    simp only [P.marginal,blend,sum_add_distrib,← mul_sum,joint]
    unfold blend at m
    constructor <;> linarith only [m.1,m.2]
  refine ⟨by simp [joint,P.b.zero,P.comp.zero],hmono,?_,?_,
    fun S T d => (ratios S T d).1,fun S T d => (ratios S T d).2⟩
  · intro S T a u ha
    rw [P.marginal,P.marginal]
    have t := triangle _ _ _ _ _ _ (P.low S) (P.comp.mono S T u) (P.top T)
      (P.b.lo S T a u ha) (P.cross S T a u ha).1 (P.d.lo S T a u ha)
    have cmp := P.comp.lo S T a u ha
    rw [one_mul] at cmp
    have l := mul_le_mul (show c*(1-(B S-D S)) ≤ 1-(B T-D T) by
      linarith [P.cap T,mul_nonneg hc (P.bot S)]) cmp
      (gain_nonneg H P.comp.mono _ _) (pos T)
    unfold blend at *
    linarith only [l,t]
  · intro S T a u ha
    rw [P.marginal,P.marginal]
    have t := triangle _ _ _ _ _ _ (show 0 ≤ 1-H T by linarith [P.top T])
      (sub_le_sub_left (P.comp.mono S T u) 1) (by linarith [P.low S])
      (P.d.hi S T a u ha) (P.cross S T a u ha).2 (P.b.hi S T a u ha)
    have l := mul_le_mul (sub_le_sub_left (P.order S T u) 1) (P.comp.hi S T a u ha)
      (mul_nonneg (sub_nonneg.mpr hb) (gain_nonneg H P.comp.mono _ _)) (pos S)
    unfold blend at *
    linarith only [l,t]
end Panel
end
end WeaklyModularCurvature.Triples
