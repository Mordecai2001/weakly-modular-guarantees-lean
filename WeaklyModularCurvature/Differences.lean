import WeaklyModularCurvature.Count

namespace WeaklyModularCurvature.Interaction
open Finset
noncomputable section

lemma eval_compact (f : ℕ → ℝ) (z : f 0 = 0) (r : Row) :
    evalRow f (compact r) = evalRow f r := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨x,a⟩ := p
    unfold compact at *
    by_cases h : x = 0
    · simp [h,z,evalRow,ih]
    by_cases e : a = 0
    · simp [e,evalRow,ih]
    simp [h,e,evalRow,ih]

def mask (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

lemma alt_formula (f : ℕ → ℝ) (t m : ℕ) (S : Finset ℕ) (high : ∀ i ∈ S, m ≤ i)
    (a : ℤ) :
    evalRow f (alt m (t+mask S) a) =
      a * diff (List.range m).reverse (fun U => f (t+mask U)) S := by
  induction m generalizing S a with
  | zero => simp [alt,evalRow,diff]
  | succ m ih =>
    have n : m ∉ S := fun h => Nat.not_succ_le_self m (high _ h)
    have e : t+mask S+2^m = t+mask (insert m S) := by
      unfold mask; rw [sum_insert n]; omega
    rw [alt,append_eval,e,ih S (fun i hi => le_trans (Nat.le_succ _) (high i hi)),
      ih (insert m S) (by
        intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact le_rfl
        exact le_trans (Nat.le_succ _) (high i h))]
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,diff]
    push_cast; ring

/-- Every term in a putative representation omits one coordinate,
possibly a different one at each fixed comparator count. -/
def lowerOrder (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ u : ℕ → Fin n → Finset ℕ → ℝ,
    (∀ t < m+2, ∀ S ⊆ range m, f (t*2^m+mask S) = ∑ j, u t j S) ∧
    ∀ t < m+2, ∀ j, ∃ i < m, ∀ S, u t j (insert i S) = u t j S

lemma diff_congr (A : Finset ℕ) (f g : Finset ℕ → ℝ)
    (he : ∀ S ⊆ A, f S = g S) (l : List ℕ) (hl : ∀ i ∈ l, i ∈ A)
    (S : Finset ℕ) (hs : S ⊆ A) : diff l f S = diff l g S := by
  induction l generalizing S with
  | nil => exact he S hs
  | cons i l ih =>
    have h := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [diff,diff,h _ (insert_subset (hl i (by simp)) hs),h _ hs]

theorem add_differences {m : ℕ} {f : ℕ → ℝ} (hf : feasible m f) (low : lowerOrder m f) :
    checks m true f := by
  obtain ⟨n,u,rep,miss⟩ := low
  have zero (t) (ht : t < m+2) (a : ℤ) :
      evalRow f (compact (alt m (t*2^m) a)) = 0 := by
    rw [eval_compact f hf.1]
    have e := alt_formula f (t*2^m) m ∅ (by simp) a
    simp only [show mask ∅ = 0 by simp [mask],add_zero] at e
    rw [e,diff_congr (range m) _ (fun S => ∑ j, u t j S) (rep t ht) _
      (by simp) ∅ (empty_subset _),diff_sum]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j _
    obtain ⟨i,hi,om⟩ := miss t ht j
    exact cancellation _ _ i (by simp [hi]) om _
  intro x y r hr
  by_cases reg : (x < width m ∧ y < width m) ∨ x = width m
  · exact hf.2.2 x y r (by rcases reg with a|a <;> simpa [blockRows,a] using hr)
  have mk : r ∈ mixedRows m := by
    rw [blockRows,if_neg (not_or.mp reg).1,if_neg (by simpa using (not_or.mp reg).2)] at hr
    exact hr
  obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp mk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> exact (zero t (List.mem_range.mp ht) _).ge

end
end WeaklyModularCurvature.Interaction
