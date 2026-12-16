import WeaklyModularCurvature.Tile

namespace WeaklyModularCurvature.Triples
open Completion Finset
noncomputable section
set_option maxHeartbeats 1600000

variable {V : Type} [DecidableEq V] {d n : ℕ} {j : V → ℕ}
    {B D : ℕ → ℝ} {U g h β c r : ℝ}

def build (d n : ℕ) (j : V → ℕ) (U : ℝ) (f : ℕ → ℝ) : Fn V :=
  fun S => f (number d n j S)/U

theorem transfer (ok : digitsOK d n = true) (sz : room d n j)
    (tile : Tile d n c h (1-β) r U B D) (gu : g ≤ 4/5) (H : Fn V)
    (hh : Valid H g 1 1 β) (top : ∀ S, H S ≤ 1)
    (sep : ∀ S a, j a < n → gain H S a = 0) :
    Panel (build d n j U B) (build d n j U D) H g h c β := by
  let X := number d n j
  have row (A S : Finset V) (u : A ⊆ S) :=
    tile.rows _ (decode ok sz A).1 _ (decode ok sz S).1 (nested ok sz u)
  have p := tile.pos
  have compare (A S : Finset V) (a) (u : A ⊆ S) (out : a ∉ S) :
      cmp c (1-β) (gain (build d n j U B) A a) (gain (build d n j U B) S a) ∧
      cmp c (1-β) (gain (build d n j U D) A a) (gain (build d n j U D) S a) ∧
      cmp c (1-β) (gain (build d n j U B) A a) (gain (build d n j U D) S a) := by
    unfold build
    simp only [gain_number d n j B U S a out,gain_number d n j D U S a out,gain_number d n j B U A a (fun v => out (u v)),gain_number d n j D U A a (fun v => out (u v))]
    split
    next h =>
      have l := (row A S u).compare _ h (space ok sz S a out h)
      have div (x y) (l : cmp c (1-β) x y) : cmp c (1-β) (x/U) (y/U) :=
        ⟨div_nonneg l.1 p.le,by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right l.2.1 p.le,
          by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right l.2.2 p.le⟩
      exact ⟨div _ _ l.1,div _ _ l.2.1,div _ _ l.2.2⟩
    simp [cmp]
  have endpoint (f : ℕ → ℝ) (zero : f 0 = 0)
      (le : ∀ A S a, A ⊆ S → a ∉ S →
        cmp c (1-β) (gain (build d n j U f) A a) (gain (build d n j U f) S a))
      (step : ∀ A S, A ⊆ S → ratios h (f (X S)-f (X A)) (mass d n (X A) (X S) f)) :
      Valid (build d n j U f) g h c β := by
    have mono (A S) (sub : A ⊆ S) : build d n j U f A ≤ build d n j U f S := by
      have l := chain_sum_le (build d n j U f) A (fun _ => 0) (S \ A)
        (fun T _ t ht h => (le _ _ t (Subset.refl (A ∪ T)) (by simp [(mem_sdiff.mp ht).2,h])).1)
      rw [union_sdiff_self_eq_union,union_eq_right.mpr sub] at l
      simpa using l
    refine ⟨by simp [build,number,zero],mono,fun A S a u ha => (le A S a u ha).2.1,
      fun A S a u ha => (le A S a u ha).2.2,?_,?_⟩
    · intro A T dis
      apply (mul_le_mul_of_nonneg_right gu (sub_nonneg.mpr (mono A _ subset_union_left))).trans
      have e := (step A (A∪T) subset_union_left).1
      unfold X at e
      unfold build; rw [sum_number ok sz _ _ _ _ dis,← sub_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) p.le
    intro A T dis
    unfold build; rw [sum_number ok sz _ _ _ _ dis,← sub_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (step A _ subset_union_left).2 p.le
  have z := tile.path 0 (Nat.zero_le _)
  simp only [stop,Nat.sub_zero,Nat.sub_self,Nat.cast_zero,zero_mul] at z
  refine ⟨endpoint B z.1 (fun A S a u ha => (compare A S a u ha).1)
    (fun A S u => (row A S u).b),
    endpoint D z.2.1 (fun A S a u ha => (compare A S a u ha).2.1)
    (fun A S u => (row A S u).e),hh,top,?_,?_,?_,
    fun A S a u ha => (compare A S a u ha).2.2.2,?_⟩
  · intro S a
    by_cases e : j a < n
    · exact .inl (sep S a e)
    by_cases v : a ∈ S
    · simp [gain,v]
    right; unfold build; rw [gain_number d n j B U S a v,gain_number d n j D U S a v,ite_eq_right e,ite_eq_right e]; exact ⟨rfl,rfl⟩
  · intro A S u
    unfold build; rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (row A S u).order p.le
  · intro S
    unfold build; rw [← sub_div,div_le_iff₀ p]
    exact (row S S (Subset.refl _)).cap
  · intro A T dis
    have e := (row A (A∪T) subset_union_left).mix
    unfold build
    rw [sum_number ok sz _ _ _ _ dis]
    field_simp
    linarith

end
end WeaklyModularCurvature.Triples
