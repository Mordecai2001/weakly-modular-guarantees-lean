import Mathlib

/-! # Obstruction by mixed differences

The last-batch reduction leaves one binary coordinate for each earlier
singleton choice. Dependence on the comparator count is unrestricted.
The integer checker treats row weights as part of the rows.
-/
open Finset
namespace WeaklyModularCurvature.Interaction

noncomputable section
variable {I : Type} [DecidableEq I]

def diff : List I → (Finset I → ℝ) → Finset I → ℝ
  | [], f, s => f s
  | i::l, f, s => diff l f (insert i s) - diff l f s

lemma insensitive (l : List I) (f : Finset I → ℝ) (i : I)
    (hi : ∀ s, f (insert i s) = f s) (s : Finset I) :
    diff l f (insert i s) = diff l f s := by
  induction l generalizing s with
  | nil => exact hi s
  | cons j l ih => rw [diff, diff,insert_comm,ih,ih]

theorem cancellation (l : List I) (f : Finset I → ℝ) (i : I)
    (mem : i ∈ l) (hi : ∀ s, f (insert i s) = f s) (s : Finset I) :
    diff l f s = 0 := by
  induction l generalizing s with
  | nil => simp at mem
  | cons j l ih =>
    rw [diff]
    rcases List.mem_cons.mp mem with rfl|h
    · rw [insensitive l f i hi,sub_self]
    · rw [ih h,ih h,sub_self]

lemma diff_sum {J : Type} (A : Finset J) (f : J → Finset I → ℝ)
    (l : List I) (s : Finset I) :
    diff l (fun x => ∑ j ∈ A, f j x) s = ∑ j ∈ A, diff l (f j) s := by
  induction l generalizing s with
  | nil => simp [diff]
  | cons i l ih => simp only [diff,ih,sum_sub_distrib]

/-- Arbitrary sums of lower-order terms, even with a different missing
coordinate in each summand and on each comparator slice. -/
theorem obstruction {J : Type} (l : List I) (A : Finset J) (T : Finset ℕ)
    (f : ℕ → Finset I → ℝ) (c : ℕ → ℝ) (v b : ℝ) (gap : v < b)
    (dual : (∑ t ∈ T, c t * diff l (f t) ∅) ≤ v-b) :
    ¬ ∃ g : ℕ → J → Finset I → ℝ,
      (∀ t ∈ T, ∀ s, f t s = ∑ j ∈ A, g t j s) ∧
      (∀ t ∈ T, ∀ j ∈ A, ∃ i ∈ l, ∀ s, g t j (insert i s) = g t j s) := by
  rintro ⟨g,rep,miss⟩
  have zero : ∀ t ∈ T, c t * diff l (f t) ∅ = 0 := by
    intro t ht
    rw [funext (rep t ht),diff_sum]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j hj
    obtain ⟨i,hm,h⟩ := miss t ht j hj
    exact cancellation l _ i hm h _
  rw [sum_eq_zero zero] at dual
  linarith

end

abbrev Row := List (ℕ × ℤ)

noncomputable def evalRow (x : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | (j,a)::r => (a:ℝ)*x j + evalRow x r

def split (bit : Bool) : Row → Row
  | [] => []
  | (j,a)::r =>
    if (j%2 == 1) == bit then (j/2,a)::split bit r else split bit r

def tally : Row → ℤ
  | [] => 0
  | (_,a)::r => a + tally r

def allZero : Row → Bool
  | [] => true
  | (j,_)::r => (j == 0) && allZero r

def balanced : ℕ → Row → Bool
  | 0,r => allZero r && (tally r == 0)
  | n+1,r => balanced n (split false r) && balanced n (split true r)

noncomputable section
lemma eval_split (x : ℕ → ℝ) (r : Row) :
    evalRow x r = evalRow (fun j => x (2*j)) (split false r) +
      evalRow (fun j => x (2*j+1)) (split true r) := by
  induction r with
  | nil => simp [evalRow,split]
  | cons p r ih =>
    obtain ⟨j,a⟩ := p
    by_cases h : j%2 = 1
    · simp [split,h,evalRow,ih,show 2*(j/2)+1=j by omega]
      ring
    · simp [split,h,evalRow,ih,show 2*(j/2)=j by omega]
      <;> ring

lemma leaf (x : ℕ → ℝ) (r : Row) (h : allZero r = true) :
    evalRow x r = (tally r : ℝ)*x 0 := by
  induction r with
  | nil => simp [evalRow,tally]
  | cons p r ih =>
    obtain ⟨j,a⟩ := p
    simp [allZero] at h
    simp [evalRow,tally,h.1,ih h.2,add_mul]

lemma sound (n : ℕ) (r : Row) (h : balanced n r = true) (x : ℕ → ℝ) :
    evalRow x r = 0 := by
  induction n generalizing r x with
  | zero =>
    simp [balanced] at h
    rw [leaf x r h.1,h.2]
    simp
  | succ n ih =>
    simp only [balanced,Bool.and_eq_true] at h
    rw [eval_split,ih _ h.1,ih _ h.2,add_zero]

lemma append_eval (x : ℕ → ℝ) (r s : Row) :
    evalRow x (r ++ s) = evalRow x r + evalRow x s := by
  induction r with
  | nil => simp [evalRow]
  | cons p r ih => rcases p with ⟨j,a⟩; simp [evalRow,ih,add_assoc]

lemma combined (x : ℕ → ℝ) (rows : List Row) (ok : ∀ r ∈ rows, 0 ≤ evalRow x r) :
    0 ≤ evalRow x rows.flatten := by
  induction rows with
  | nil => simp [evalRow]
  | cons r rs ih =>
    rw [List.flatten_cons,append_eval]
    exact add_nonneg (ok r (by simp)) (ih (fun a ha => ok a (by simp [ha])))

/-- Nonnegative weighted rows plus the negative of the proposed inequality
cancel in every column. The conclusion is over arbitrary real inputs. -/
theorem lower (n : ℕ) (rows : List Row) (target : Row)
    (h : balanced n (target ++ rows.flatten) = true)
    (x : ℕ → ℝ) (ok : ∀ r ∈ rows, 0 ≤ evalRow x r) :
    evalRow x target ≤ 0 := by
  have e := sound _ _ h x
  rw [append_eval] at e
  linarith [combined x rows ok]

end
end WeaklyModularCurvature.Interaction
