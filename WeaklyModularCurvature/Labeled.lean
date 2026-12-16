import WeaklyModularCurvature.Grid

namespace WeaklyModularCurvature.Interaction
open Finset Completion
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V] {m : ℕ}
def pop (b : V → ℕ) (A : Finset V) (j : ℕ) := (A.filter fun a => b a = j).card
def code (m : ℕ) (b : V → ℕ) (A : Finset V) :=
  ∑ a ∈ A, if b a ≤ m then step m (b a) else 0
def fits (m : ℕ) (b : V → ℕ) : Prop :=
  ∀ A i, i ≤ m → pop b A i ≤ if i = 0 then m+1 else 1
variable {b : V → ℕ}

lemma pop_insert (A : Finset V) (a) (ha : a ∉ A) (i) :
    pop b (insert a A) i = pop b A i + if b a = i then 1 else 0 := by
  by_cases e : b a = i <;> simp [pop,filter_insert,e,ha]

lemma available (cap : fits m b) (A : Finset V) (a) (ha : a ∉ A) (i : b a ≤ m)
    (h : digit m (code m b A) (b a) = pop b A (b a)) :
    room m (code m b A) (b a) = true := by
  have u := cap (insert a A) (b a) i
  rw [pop_insert _ _ ha,ite_eq_left rfl] at u
  unfold room
  rw [h]; exact decide_eq_true u

theorem decoding (ok : grid m = true) (cap : fits m b) (A : Finset V) :
    code m b A < width m ∧ ∀ i ≤ m, digit m (code m b A) i = pop b A i := by
  have mem (i) (hi : i ≤ m) : i ∈ axes m := List.mem_range.mpr (by omega)
  obtain ⟨z,stepOK⟩ := Bool.and_eq_true_iff.mp ok
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨by simp [code,width],?_⟩
    intro i hi
    simpa [code,pop] using (List.all_eq_true.mp z i (mem i hi))
  | @insert a A ha ih =>
    have e : code m b (insert a A) = code m b A + if b a ≤ m then step m (b a) else 0 := by
      simp [code,sum_insert ha,add_comm]
    rw [e]
    by_cases hi : b a ≤ m
    · have av := available cap A a ha hi (ih.2 _ hi)
      have h := List.all_eq_true.mp (List.all_eq_true.mp stepOK _ (List.mem_range.mpr ih.1)) _
        (mem _ hi)
      simp only [av,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [ite_eq_left hi]
      refine ⟨h.1,?_⟩
      intro i u
      rw [pop_insert _ _ ha,← ih.2 i u]
      exact beq_iff_eq.mp (List.all_eq_true.mp h.2 _ (mem _ u))
    rw [ite_eq_right hi,add_zero]
    refine ⟨ih.1,?_⟩
    intro i u
    rw [pop_insert _ _ ha,ite_eq_right (show b a ≠ i by omega),add_zero,ih.2 i u]

lemma is_nested (ok : grid m = true) (cap : fits m b) {A B : Finset V} (sub : A ⊆ B) :
    nested m (code m b A) (code m b B) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
  apply decide_eq_true
  rw [(decoding ok cap A).2 i h,(decoding ok cap B).2 i h]
  exact card_le_card (filter_subset_filter _ sub)

lemma coded_gain (m : ℕ) (f : ℕ → ℝ) (b : V → ℕ) (A) (a) (ha : a ∉ A) :
    gain (fun S => f (code m b S)) A a =
      if b a ≤ m then f (code m b A+step m (b a))-f (code m b A) else 0 := by
  by_cases hi : b a ≤ m <;> simp [gain,code,sum_insert ha,hi,add_comm]

lemma coded_sum (ok : grid m = true) (cap : fits m b) (f : ℕ → ℝ)
    (A T : Finset V) (dis : Disjoint A T) :
    (∑ a ∈ T, gain (fun S => f (code m b S)) A a) = start m f (code m b A) (code m b (A∪T)) := by
  let v := fun i => f (code m b A+step m i)-f (code m b A)
  have d (i) (hi : i ∈ range (m+1)) :
      (diffCount m (code m b A) (code m b (A∪T)) i:ℝ)*v i =
        ∑ a ∈ T, if b a = i then v i else 0 := by
    have il := Nat.le_of_lt_succ (mem_range.mp hi)
    have e : pop b (A∪T) i = pop b A i + pop b T i := by
      unfold pop; rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
    rw [diffCount,(decoding ok cap _).2 _ il,(decoding ok cap _).2 _ il,e,← sum_filter,
      sum_const,nsmul_eq_mul]
    push_cast; unfold pop; ring
  unfold start
  rw [sum_congr rfl d,sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [coded_gain _ _ _ _ _ (disjoint_right.mp dis ha)]
  simp [v]

/-- All four global conditions, on every labeled set and at all
increment sizes. Extra labels of color greater than m have zero gain. -/
theorem labeled (ok : grid m = true) (cap : fits m b) {f : ℕ → ℝ} (hf : feasible m f) :
    Valid (fun S => f (code m b S)) (4/5) (17/20) (1/20) (1/2) := by
  let F := fun S => f (code m b S)
  have d := decoding ok cap
  have pos (A) (a) (ha : a ∉ A) : 0 ≤ gain F A a := by
    unfold F
    rw [coded_gain _ _ _ _ _ ha]
    split
    next h => exact count_mono hf (d A).1 h (available cap A a ha h ((d A).2 _ h))
    exact le_rfl
  have cur (A B) (a) (u : A ⊆ B) (ha : a ∉ B) :
      1/20*gain F A a ≤ gain F B a ∧ (1-1/2)*gain F B a ≤ gain F A a := by
    unfold F
    rw [coded_gain _ _ _ _ _ ha,coded_gain _ _ _ _ _ (fun t => ha (u t))]
    split
    next h => exact count_curvature hf (d A).1 (d B).1 (is_nested ok cap u) h (available cap B a ha h ((d B).2 _ h))
    simp
  refine ⟨by simpa [code] using hf.1,?_,fun A B a u ha => (cur A B a u ha).1,
    fun A B a u ha => (cur A B a u ha).2,?_,?_⟩
  · intro A B u
    have l := chain_sum_le F A (fun _ => 0) (B \ A)
      (fun T _ t ht h => pos _ _ (by simp [(mem_sdiff.mp ht).2,h]))
    rw [union_sdiff_self_eq_union,union_eq_right.mpr u] at l
    simpa using l
  · intro A T h
    rw [coded_sum ok cap f _ _ h]
    exact (count_ratios hf (d A).1 (d _).1 (is_nested ok cap subset_union_left)).1
  · intro A T h
    rw [coded_sum ok cap f _ _ h]
    exact (count_ratios hf (d A).1 (d _).1 (is_nested ok cap subset_union_left)).2
end
end WeaklyModularCurvature.Interaction
