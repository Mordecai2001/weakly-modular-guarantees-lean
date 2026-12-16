import WeaklyModularCurvature.Comparator

/-! The fixed-overlap qualification in the prefix theorem. -/
noncomputable section
namespace WeaklyModularCurvature.Prefix
open Finset Completion Triples JT
set_option maxHeartbeats 1000000

/-- With a singleton first batch inside a two-element comparator, the
prefix objective is always exactly the comparator value. -/
lemma inside_cost {V : Type} [DecidableEq V] (F : Finset V → ℝ)
    (A O : Finset V) (size : O.card = 2) (one : A.card = 1) (sub : A ⊆ O) :
    F A + mean F A O = F O := by
  have t : (O \ A).card = 1 := by rw [card_sdiff_of_subset sub,size,one]
  obtain ⟨b,e⟩ := card_eq_one.mp t
  have u : insert b A = O := by rw [← singleton_union,← e,sdiff_union_of_subset sub]
  simp [mean,e,gain,u]

/-- Two complementary items tie at 1/3 initially. Taking either one leaves
a price of 2/3. This minimizes the prefix objective subject to overlap. -/
theorem fixed_pattern :
    ∃ F : Finset (Fin 2) → ℝ, ∃ Q : ℕ → Finset (Fin 2),
      Valid F (2/3) 1 1 (1/2) ∧ F univ = 1 ∧ Path F Q 1 1 ∧
      Q 0 ⊆ univ ∧
      (∀ (G : Finset (Fin 2) → ℝ) (R : ℕ → Finset (Fin 2)), Valid G (2/3) 1 1 (1/2) → G univ = 1 → Path G R 1 1 → R 0 ⊆ univ →
        F (Q 0) + mean F (Q 0) univ ≤ G (R 0) + mean G (R 0) univ) ∧
      ∃ a ∈ Q 0, gain F ∅ a < mean F (Q 0) univ := by
  let D := Base.make (q := 1) (l := 2) (g := 2/3) (β := 1/2) (univ : Finset (Fin 2))
    (by simp) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have eq : D.O = univ := rfl
  have h : D.H univ = 1 := D.hO
  have price (a : Fin 2) : gain D.H ∅ a = 1/3 := by
    have e := D.norm
    norm_num at e
    rw [D.row_gain ∅ (by simp),cnt_gain _ _ _ (by simp),eq]
    simp [cnt]; linarith
  let Q := fun _ : ℕ => ({0} : Finset (Fin 2))
  have path : Path D.H Q 1 1 := by
    refine ⟨fun _ _ => card_singleton _,?_,?_⟩
    · intro i hi; have : i=0 := by omega
      subst i; simp [runA]
    intro i hi a _ b _ _
    have : i=0 := by omega
    subst i
    change gain D.H ∅ b ≤ gain D.H ∅ a
    rw [price,price]
  have total := (inside_cost D.H (Q 0) univ (by simp) (path.size 0 (by decide)) (subset_univ _)).trans h
  refine ⟨D.H,Q,D.valid,h,path,subset_univ _,?_,0,by simp [Q],?_⟩
  · intro G R _ norm run sub
    rw [total,inside_cost G _ _ (by simp) (run.size 0 (by decide)) sub,norm]
  have a := price 0
  rw [gain,D.valid.zero,sub_zero] at a
  rw [price]
  change D.H (Q 0) = 1/3 at a
  linarith only [a,total]
end WeaklyModularCurvature.Prefix
