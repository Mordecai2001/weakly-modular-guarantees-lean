import WeaklyModularCurvature.Differences
import WeaklyModularCurvature.Cut
namespace WeaklyModularCurvature.Interaction
open Finset Completion
noncomputable section
set_option maxHeartbeats 1200000

def start (m : ℕ) (f : ℕ → ℝ) (x y : ℕ) :=
  ∑ i ∈ range (m+1), (diffCount m x y i:ℝ)*(f (x+step m i)-f x)

lemma eval_steps (l : List ℕ) (m x y : ℕ) (a : ℤ) (f : ℕ → ℝ) :
    evalRow f (l.map fun i => (x+step m i,a*diffCount m x y i)) =
      a*((l.map fun i => (diffCount m x y i:ℝ)*f (x+step m i)).sum) := by
  induction l with
  | nil => simp [evalRow]
  | cons i l ih => simp [evalRow,ih,mul_assoc,mul_add]

variable {m x y i : ℕ} {f : ℕ → ℝ}

lemma local_rows (hf : feasible m f) (hx : x < width m) (hy : y < width m) :
    ∀ r ∈ pairRows m x y, 0 ≤ evalRow f r := by
  intro r h
  exact hf.2.2 x y r (by simpa [blockRows,hx,hy] using h)

theorem count_mono (hf : feasible m f) (hx : x < width m)
    (hi : i ≤ m) (free : room m x i = true) : 0 ≤ f (x+step m i)-f x := by
  have t := local_rows hf hx hx
  simp only [pairRows,beq_self_eq_true,ite_true] at t
  have a := t _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),free⟩,rfl⟩)
  rw [eval_compact _ hf.1] at a
  simp only [evalRow] at a
  push_cast at a
  linarith

theorem count_curvature (hf : feasible m f) (hx : x < width m) (hy : y < width m)
    (le : nested m x y = true) (hi : i ≤ m) (free : room m y i = true) :
    (1/20)*(f (x+step m i)-f x) ≤ f (y+step m i)-f y ∧
    (1-1/2)*(f (y+step m i)-f y) ≤ f (x+step m i)-f x := by
  by_cases eq : x=y
  · subst y
    constructor <;> linarith [count_mono hf hx hi free]
  have t := local_rows hf hx hy
  simp only [pairRows,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false,le,ite_true] at t
  have a : i ∈ (axes m).filter (room m y) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),free⟩
  have l := t _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,a,List.mem_cons_self⟩)))
  have u := t _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,a,List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  rw [eval_compact _ hf.1] at l u
  norm_num [evalRow] at l u
  constructor <;> linarith

theorem count_ratios (hf : feasible m f) (hx : x < width m) (hy : y < width m)
    (le : nested m x y = true) :
    4/5*(f y-f x) ≤ start m f x y ∧ (17/20)*start m f x y ≤ f y-f x := by
  by_cases eq : x=y
  · subst y; simp [start,diffCount]
  have t := local_rows hf hx hy
  simp only [pairRows,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false,le,ite_true,
    List.cons_append,List.nil_append] at t
  have l := t _ List.mem_cons_self
  have u := t _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [eval_compact _ hf.1] at l u
  simp only [List.cons_append,List.nil_append,evalRow,eval_steps] at l u
  have s : start m f x y =
      ((axes m).map fun i => (diffCount m x y i:ℝ)*f (x+step m i)).sum -
        (((axes m).map (diffCount m x y)).sum:ℝ)*f x := by
    unfold start
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    unfold axes
    rw [← List.sum_toFinset _ (show (List.range (m+1)).Nodup from List.nodup_range),← List.sum_toFinset _ (show (List.range (m+1)).Nodup from List.nodup_range)]
    have e : (List.range (m+1)).toFinset = range (m+1) := by ext; simp
    simp [e]
  rw [s]
  push_cast at l u ⊢
  constructor <;> linarith

/-- A finite, kernel-checked successor law for the mixed-radix layout. -/
def grid (m : ℕ) : Bool :=
  (axes m).all (fun i => digit m 0 i == 0) &&
  (List.range (width m)).all fun x =>
    (axes m).all fun i =>
      !room m x i || (decide (x+step m i < width m) &&
        (axes m).all fun j => digit m (x+step m i) j == digit m x j + if i=j then 1 else 0)

theorem grid4 : grid 4 = true := by decide +kernel
theorem grid5 : grid 5 = true := by decide +kernel

end
end WeaklyModularCurvature.Interaction
