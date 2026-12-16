import Mathlib

/-! # Fractional inclusion probabilities for ordered triples
A finite binary mixture is enough. We never require a continuous sampler. -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Triples
variable {I : Type} [Fintype I] [DecidableEq I]

inductive Lottery (n : ℕ) : (I → ℝ) → Prop
  | pick (S : Finset I) (h : S.card ≤ n) : Lottery n (fun i => if i ∈ S then 1 else 0)
  | mix {x y : I → ℝ} (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hx : Lottery n x) (hy : Lottery n y) :
      Lottery n (fun i => t*x i+(1-t)*y i)

def partials (x : I → ℝ) := univ.filter fun i => 0 < x i ∧ x i < 1

def shift (x : I → ℝ) (a b : I) (s : ℝ) (i : I) :=
  x i + (if i = a then s else 0) - (if i = b then s else 0)

lemma move (x : I → ℝ) (a b : I) (hne : a ≠ b)
    (ha : a ∈ partials x) (hb : b ∈ partials x) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (s : ℝ) (hs : s = min (1-x a) (x b)) :
    (∀ i, 0 ≤ shift x a b s i ∧ shift x a b s i ≤ 1) ∧
    (∑ i, shift x a b s i) = ∑ i, x i ∧
    (partials (shift x a b s)).card < (partials x).card := by
  have h₁ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp hb).2
  have sn : 0 < s := by rw [hs]; exact lt_min (by linarith) h₂.1
  have sa : s ≤ 1-x a := hs.le.trans (min_le_left _ _)
  have sb : s ≤ x b := hs.le.trans (min_le_right _ _)
  refine ⟨?_,?_,card_lt_card ⟨?_,?_⟩⟩
  · intro i
    by_cases e : i=a
    · subst i; simp [shift,hne]; constructor <;> linarith
    by_cases f : i=b
    · subst i; simp [shift,hne.symm]; constructor <;> linarith
    simpa [shift,e,f] using box i
  · simp [shift,sum_sub_distrib,sum_add_distrib]
  · intro i hi
    by_cases e : i=a
    · exact e.symm ▸ ha
    by_cases f : i=b
    · exact f.symm ▸ hb
    simpa [partials,shift,e,f] using hi
  · intro h
    have l := (mem_filter.mp (h ha)).2.2
    have r := (mem_filter.mp (h hb)).2.1
    simp [shift,hne,hne.symm] at l r
    rw [hs] at l r
    rcases le_total (1-x a) (x b) with hl|hr
    · rw [min_eq_left hl] at l; linarith
    · rw [min_eq_right hr] at r; linarith

/-- Uniform matroid polytope, including slack and arbitrary real weights. -/
theorem lottery {n : ℕ} (x : I → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (capacity : ∑ i, x i ≤ (n:ℝ)) : Lottery n x := by
  by_cases pair : ∃ a ∈ partials x, ∃ b ∈ partials x, a ≠ b
  · obtain ⟨a,ha,b,hb,hne⟩ := pair
    let s := min (1-x a) (x b)
    let t := min (1-x b) (x a)
    obtain ⟨bp,sp,cp⟩ := move x a b hne ha hb box s rfl
    obtain ⟨bm,sm,cm⟩ := move x b a hne.symm hb ha box t rfl
    have hp : Lottery n (shift x a b s) := lottery _ bp (sp.le.trans capacity)
    have hm : Lottery n (shift x b a t) := lottery _ bm (sm.le.trans capacity)
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    have hs : 0 < s := lt_min (by linarith) h₂.1
    have ht : 0 < t := lt_min (by linarith) h₁.1
    have st : 0 < s+t := by positivity
    have e : (fun i => (t/(s+t))*shift x a b s i +
        (1-t/(s+t))*shift x b a t i) = x := by
      funext i
      unfold shift
      split_ifs <;> field_simp <;> ring
    rw [← e]
    exact .mix _ (by positivity) ((div_le_one st).mpr (by linarith)) hp hm
  let S := univ.filter fun i => x i = 1
  have sumS : (S.card:ℝ) = ∑ i ∈ S, x i := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i h => (mem_filter.mp h).2)]
    simp [S]
  have le : (S.card:ℝ) ≤ n := sumS.le.trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (box i).1)).trans capacity)
  have low : Lottery n (fun i => if i ∈ S then 1 else 0) := .pick S (by exact_mod_cast le)
  have binary : ∀ i, i ∉ partials x → x i ≠ 1 → x i = 0 := by
    intro i hi ne
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (box i).1 (Ne.symm h),
      lt_of_le_of_ne (box i).2 ne⟩)
  by_cases ex : (partials x).Nonempty
  · obtain ⟨a,ha⟩ := ex
    have h := (mem_filter.mp ha).2
    have out : a ∉ S := by simp [S,h.2.ne]
    have strict : (S.card:ℝ) < n := by
      have b := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert a S))
        (fun i _ _ => (box i).1)).trans capacity
      rw [sum_insert out,← sumS] at b
      linarith
    have top : Lottery n (fun i => if i ∈ insert a S then 1 else 0) :=
      .pick _ (by rw [card_insert_of_notMem out]; exact Nat.succ_le_of_lt (by exact_mod_cast strict))
    have eq : (fun i => x a*(if i ∈ insert a S then 1 else 0) +
        (1-x a)*(if i ∈ S then 1 else 0)) = x := by
      funext i
      by_cases e : i=a
      · subst i; simp [out]
      have hi : i ∉ partials x := fun hi => pair ⟨i,hi,a,ha,e⟩
      by_cases v : x i = 1
      · simp [S,v]
      · have z := binary i hi v
        simp [S,e,z]
    rw [← eq]
    exact .mix _ h.1.le h.2.le top low
  · have eq : (fun i => if i ∈ S then (1:ℝ) else 0) = x := by
      funext i
      by_cases v : x i = 1
      · simp [S,v]
      · simp [S,binary i (fun h => ex ⟨i,h⟩) v]
    exact eq ▸ low
termination_by (partials x).card
decreasing_by all_goals assumption

end WeaklyModularCurvature.Triples
