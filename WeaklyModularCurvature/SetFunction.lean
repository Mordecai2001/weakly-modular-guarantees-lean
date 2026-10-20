import WeaklyModularCurvature.Glue

/-!
# Theorem 1 end to end: from the set function to the guarantee

This file models a set function `F` on finite sets of a type `V`, the parameters of
Definition 1 (`γ`), Definition 2 (`η`, for batches of at most `q` items) and Definition 3
(`α`), and a run of batch greedy (Algorithm 1), given by its batches `Q 0, Q 1, …`. It proves
the round inequalities of Appendix B from these definitions and then Theorem 1 from
`theorem1_scalar`.

The credited gains of Appendix B are taken in the inside-first listing: the items of
`Q i ∩ O` are credited first, so their total credit is
`v i = F (A i ∪ (Q i ∩ O)) - F (A i)`, and the items of `Q i \ O` receive the rest,
`u i = F (A (i+1)) - F (A i ∪ (Q i ∩ O))`. These are the sums of the `δ_a` of Appendix B.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- The gain `ρ_j(S) = F(S ∪ {j}) - F(S)`. -/
def gain (F : Finset V → ℝ) (S : Finset V) (j : V) : ℝ := F (insert j S) - F S

/-- The sets `A_i` of a run: `A 0 = ∅` and `A (i+1) = A i ∪ Q i`. -/
def runA (Q : ℕ → Finset V) : ℕ → Finset V
  | 0 => ∅
  | i + 1 => runA Q i ∪ Q i

/-! ### The parameter inequalities along a run

The proofs of Theorems 1 and 2 use Definitions 1 to 4 and Definition 2 at `S = ∅` only at
sets that the run visits, for every possible `O`. The predicates below state exactly those
instances (Definition 5), so constants computed from the run alone suffice. The parameters of
the whole function satisfy them (`runSubmodRatio_of` and the lemmas after it). -/

/-- Definition 1 at the sets `A_i` of the run, for every `T` of at most `k` items. -/
def RunSubmodRatio (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (γ : ℝ) : Prop :=
  ∀ i < l, ∀ T, Disjoint (runA Q i) T → T.card ≤ k →
    γ * (F (runA Q i ∪ T) - F (runA Q i)) ≤ ∑ j ∈ T, gain F (runA Q i) j

/-- Definition 2 at the batches: `η Σ_{a ∈ Q_i} ρ_a(A_i) ≤ ρ_{Q_i}(A_i)`. -/
def RunSupermodRatio (F : Finset V → ℝ) (Q : ℕ → Finset V) (l : ℕ) (η : ℝ) : Prop :=
  ∀ i < l, η * ∑ j ∈ Q i, gain F (runA Q i) j ≤ F (runA Q i ∪ Q i) - F (runA Q i)

/-- Definition 3 for an item `t` of `Q_i`, between every `S` with `A_i ⊆ S ⊆ A_i ∪ Q_i` and every
`U ⊇ S` with at most `k` more items. -/
def RunCurvature (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (α : ℝ) : Prop :=
  ∀ i < l, ∀ t ∈ Q i, ∀ S U, runA Q i ⊆ S → S ⊆ runA Q i ∪ Q i → S ⊆ U → t ∉ U →
    (U \ S).card ≤ k → (1 - α) * gain F S t ≤ gain F U t

/-- Definition 4 with the empty base, for an item `t` of `Q_i` and every `S` with
`A_i ⊆ S ⊆ A_i ∪ Q_i`. -/
def RunInvCurvature (F : Finset V → ℝ) (Q : ℕ → Finset V) (l : ℕ) (β : ℝ) : Prop :=
  ∀ i < l, ∀ t ∈ Q i, ∀ S, runA Q i ⊆ S → S ⊆ runA Q i ∪ Q i → t ∉ S →
    (1 - β) * gain F S t ≤ gain F ∅ t

/-- Definition 2 at `S = ∅` at every `T ⊇ A_i` with at most `k` more items. -/
def RunSuperadd (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (ηs : ℝ) : Prop :=
  ∀ i < l, ∀ T, runA Q i ⊆ T → (T \ runA Q i).card ≤ k →
    ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅

lemma runSubmodRatio_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (γ : ℝ)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j) : RunSubmodRatio F Q k l γ :=
  fun i _ T hT hc => hγrat (runA Q i) T hT hc

lemma runSupermodRatio_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (q l : ℕ) (η : ℝ)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    RunSupermodRatio F Q l η :=
  fun i hi => hηrat (runA Q i) (Q i) (hQdisj i hi).symm (le_of_eq (hQcard i hi))

lemma runCurvature_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (α : ℝ)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j) :
    RunCurvature F Q k l α :=
  fun _ _ t _ S U _ _ hSU htU _ => hcurv S U t hSU htU

lemma runInvCurvature_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (l : ℕ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j) :
    RunInvCurvature F Q l β :=
  fun _ _ t _ S _ _ htS => hinv ∅ S t (Finset.empty_subset S) htS

lemma runSuperadd_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (ηs : ℝ)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅) :
    RunSuperadd F Q k l ηs :=
  fun _ _ T _ _ => hηempty T

/-! ### Curvature for a set, from curvature for single items -/

/-- Definition 3 item by item along `T`, needed only between `S ∪ T'` and `U ∪ T'` for `T' ⊆ T`:
then `F(U ∪ T) - F(U) ≥ (1-α)(F(S ∪ T) - F(S))`. -/
lemma set_curv_gen (F : Finset V → ℝ) (α : ℝ) (S U : Finset V) :
    ∀ T : Finset V,
      (∀ T' ⊆ T, ∀ t ∈ T, t ∉ T' → (1 - α) * gain F (S ∪ T') t ≤ gain F (U ∪ T') t) →
      (1 - α) * (F (S ∪ T) - F S) ≤ F (U ∪ T) - F U := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert t T ht ih =>
    intro hc
    have ih' := ih (fun T' hT' t' ht' ht'T' =>
      hc T' (hT'.trans (Finset.subset_insert _ _)) t' (Finset.mem_insert_of_mem ht') ht'T')
    have hct := hc T (Finset.subset_insert _ _) t (Finset.mem_insert_self _ _) ht
    unfold gain at hct
    rw [Finset.union_insert, Finset.union_insert]
    have key : (1 - α) * (F (insert t (S ∪ T)) - F S)
        = (1 - α) * (F (insert t (S ∪ T)) - F (S ∪ T)) + (1 - α) * (F (S ∪ T) - F S) := by ring
    linarith

/-- Definition 3 applied item by item gives `F(U ∪ T) - F(U) ≥ (1-α)(F(S ∪ T) - F(S))` for
`S ⊆ U` and `T` disjoint from `U`. -/
lemma set_curv (F : Finset V → ℝ) (α : ℝ)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j) :
    ∀ (T S U : Finset V), S ⊆ U → Disjoint T U →
      (1 - α) * (F (S ∪ T) - F S) ≤ F (U ∪ T) - F U := by
  intro T S U hSU hdisj
  refine set_curv_gen F α S U T (fun T' _ t ht htT' => ?_)
  have htU : t ∉ U := Finset.disjoint_left.mp hdisj ht
  exact hcurv _ _ t (Finset.union_subset_union hSU le_rfl) (by simp [htU, htT'])

/-! ### The quantities of a run -/

section Run

variable (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)

/-- Credit of the inside items of round `i`. -/
def vI (i : ℕ) : ℝ := F (runA Q i ∪ (Q i ∩ O)) - F (runA Q i)
/-- Credit of the outside items of round `i`. -/
def uO (i : ℕ) : ℝ := F (runA Q (i + 1)) - F (runA Q i ∪ (Q i ∩ O))
/-- `P^in_i`. -/
def Pin (i : ℕ) : ℝ := ∑ a ∈ Q i ∩ O, gain F (runA Q i) a
/-- `P^out_i`. -/
def Pout (i : ℕ) : ℝ := ∑ a ∈ Q i \ O, gain F (runA Q i) a
/-- `m_i`, the smallest round-start gain in the batch. -/
def mm (i : ℕ) : ℝ :=
  if h : (Q i).Nonempty then (Q i).inf' h (gain F (runA Q i)) else 0
/-- `K_i`, the number of items of `O` missing at the start of round `i`. -/
def Kn (i : ℕ) : ℕ := (O \ runA Q i).card
/-- `s_i`, the number of items of `O` chosen in round `i`. -/
def sn (i : ℕ) : ℕ := (Q i ∩ O).card
/-- `Out_i`. -/
def Out (i : ℕ) : ℝ := ∑ r ∈ range i, uO F Q O r
/-- `In_i`. -/
def In (i : ℕ) : ℝ := ∑ r ∈ range i, vI F Q O r

end Run

section Facts

variable (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)

lemma runA_succ (i : ℕ) : runA Q (i + 1) = runA Q i ∪ Q i := rfl

lemma gain_nonneg (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (S : Finset V) (j : V) :
    0 ≤ gain F S j := by
  unfold gain; have := hmono S (insert j S) (Finset.subset_insert _ _); linarith

/-- Appendix B: `F(A_i) = Out_i + In_i`. -/
lemma F_runA (hF0 : F ∅ = 0) (i : ℕ) : F (runA Q i) = Out F Q O i + In F Q O i := by
  induction i with
  | zero => simp [runA, Out, In, hF0]
  | succ i ih =>
    have h : uO F Q O i + vI F Q O i = F (runA Q (i + 1)) - F (runA Q i) := by
      unfold uO vI; ring
    simp only [Out, In, Finset.sum_range_succ] at ih ⊢
    linarith

lemma vI_nonneg (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (i : ℕ) : 0 ≤ vI F Q O i := by
  unfold vI; have := hmono (runA Q i) (runA Q i ∪ (Q i ∩ O)) Finset.subset_union_left
  linarith

lemma uO_nonneg (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (i : ℕ) : 0 ≤ uO F Q O i := by
  unfold uO
  have : runA Q i ∪ (Q i ∩ O) ⊆ runA Q (i + 1) := by
    rw [runA_succ]
    exact Finset.union_subset_union le_rfl Finset.inter_subset_left
  have := hmono _ _ this
  linarith

lemma mm_nonneg (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (i : ℕ) : 0 ≤ mm F Q i := by
  unfold mm
  split_ifs with h
  · exact Finset.le_inf' h _ (fun b _ => gain_nonneg F hmono _ b)
  · exact le_refl 0

lemma mm_le (i : ℕ) (a : V) (ha : a ∈ Q i) : mm F Q i ≤ gain F (runA Q i) a := by
  unfold mm
  split_ifs with h
  · exact Finset.inf'_le _ ha
  · exact absurd ⟨a, ha⟩ h

/-- `|A_i| = i q` while every batch has `q` items and avoids the earlier ones. -/
lemma card_runA (q l : ℕ) (hQcard : ∀ i < l, (Q i).card = q)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) : ∀ i ≤ l, (runA Q i).card = i * q := by
  intro i
  induction i with
  | zero => intro _; simp [runA]
  | succ i ih =>
    intro hi
    rw [runA_succ, Finset.card_union_of_disjoint (hQdisj i (by omega)).symm, ih (by omega),
      hQcard i (by omega)]
    ring

/-- `K_i = K_{i+1} + s_i`. -/
lemma Kn_succ (i : ℕ) (hdisj : Disjoint (Q i) (runA Q i)) :
    Kn Q O i = Kn Q O (i + 1) + sn Q O i := by
  unfold Kn sn
  have hset : O \ runA Q i = (O \ runA Q (i + 1)) ∪ (Q i ∩ O) := by
    ext x
    simp only [runA_succ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hxO, hxA⟩
      by_cases hxQ : x ∈ Q i
      · exact Or.inr ⟨hxQ, hxO⟩
      · exact Or.inl ⟨hxO, by tauto⟩
    · rintro (⟨hxO, hx⟩ | ⟨hxQ, hxO⟩)
      · exact ⟨hxO, fun h => hx (Or.inl h)⟩
      · exact ⟨hxO, fun h => Finset.disjoint_left.mp hdisj hxQ h⟩
  have hd : Disjoint (O \ runA Q (i + 1)) (Q i ∩ O) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [runA_succ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx hx'
    exact hx.2 (Or.inr hx'.1)
  rw [hset, Finset.card_union_of_disjoint hd]

/-- `K_i ≥ (l - i) q`. -/
lemma Kn_ge (q l : ℕ) (hO : O.card = q * l) (hQcard : ∀ i < l, (Q i).card = q)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) (i : ℕ) (hi : i ≤ l) :
    (l - i) * q ≤ Kn Q O i := by
  unfold Kn
  have h1 := Finset.card_sdiff_add_card_inter O (runA Q i)
  have h2 : (O ∩ runA Q i).card ≤ (runA Q i).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h3 := card_runA Q q l hQcard hQdisj i hi
  rw [Nat.sub_mul]
  have : i * q ≤ l * q := Nat.mul_le_mul_right q hi
  rw [mul_comm q l] at hO
  omega

end Facts

/-! ### The round inequalities -/

section Lemma6

variable (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)

/-- The curvature part of (a), from Definition 3 along the run: `F(A_i ∪ O) - F(O) ≥ (1-α) Out_i`
for every `O` of at most `k` items. -/
lemma curv_accum_run (α : ℝ) (k l : ℕ) (hcurv : RunCurvature F Q k l α)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) (hO : O.card ≤ k) :
    ∀ i ≤ l, (1 - α) * Out F Q O i ≤ F (runA Q i ∪ O) - F O := by
  intro i
  induction i with
  | zero => intro _; simp [Out, runA]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hdisj := hQdisj i (by omega)
    -- add the items of T = Q i \ O to S = A i ∪ (Q i ∩ O) and to U = A i ∪ O
    have hc := set_curv_gen F α (runA Q i ∪ (Q i ∩ O)) (runA Q i ∪ O) (Q i \ O)
      (fun T' hT' t ht htT' => by
        have htQ : t ∈ Q i := (Finset.mem_sdiff.mp ht).1
        have htO : t ∉ O := (Finset.mem_sdiff.mp ht).2
        have htA : t ∉ runA Q i := Finset.disjoint_left.mp hdisj htQ
        apply hcurv i (by omega) t htQ
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · apply Finset.union_subset (Finset.union_subset_union le_rfl Finset.inter_subset_left)
          exact (hT'.trans Finset.sdiff_subset).trans Finset.subset_union_right
        · exact Finset.union_subset_union
            (Finset.union_subset_union le_rfl Finset.inter_subset_right) le_rfl
        · simp [htA, htO, htT']
        · refine le_trans (Finset.card_le_card ?_) hO
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx
          tauto)
    have e1 : runA Q i ∪ (Q i ∩ O) ∪ (Q i \ O) = runA Q (i + 1) := by
      rw [runA_succ]
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have e2 : runA Q i ∪ O ∪ (Q i \ O) = runA Q (i + 1) ∪ O := by
      rw [runA_succ]
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [e1, e2] at hc
    have hOut : Out F Q O (i + 1) = Out F Q O i + uO F Q O i := by
      simp [Out, Finset.sum_range_succ]
    rw [hOut]
    unfold uO
    have key : (1 - α) * (Out F Q O i + (F (runA Q (i + 1)) - F (runA Q i ∪ (Q i ∩ O))))
        = (1 - α) * Out F Q O i
          + (1 - α) * (F (runA Q (i + 1)) - F (runA Q i ∪ (Q i ∩ O))) := by ring
    linarith

/-- The curvature part of (a): `F(A_i ∪ O) - F(O) ≥ (1-α) Out_i`. -/
lemma curv_accum (α : ℝ)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (l : ℕ) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    ∀ i ≤ l, (1 - α) * Out F Q O i ≤ F (runA Q i ∪ O) - F O :=
  curv_accum_run F Q O α O.card l (runCurvature_of F Q O.card l α hcurv) hQdisj le_rfl

/-- The greedy part of (a): `Σ_{o ∈ O \ A_i} ρ_o(A_i) ≤ P^in_i + K_{i+1} m_i`. -/
lemma greedy_sum (i : ℕ) (hdisj : Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a) (hne : (Q i).Nonempty) :
    ∑ o ∈ O \ runA Q i, gain F (runA Q i) o
      ≤ Pin F Q O i + (Kn Q O (i + 1) : ℝ) * mm F Q i := by
  have hset : O \ runA Q i = (O \ runA Q (i + 1)) ∪ (Q i ∩ O) := by
    ext x
    simp only [runA_succ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hxO, hxA⟩
      by_cases hxQ : x ∈ Q i
      · exact Or.inr ⟨hxQ, hxO⟩
      · exact Or.inl ⟨hxO, by tauto⟩
    · rintro (⟨hxO, hx⟩ | ⟨hxQ, hxO⟩)
      · exact ⟨hxO, fun h => hx (Or.inl h)⟩
      · exact ⟨hxO, fun h => Finset.disjoint_left.mp hdisj hxQ h⟩
  have hd : Disjoint (O \ runA Q (i + 1)) (Q i ∩ O) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [runA_succ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx hx'
    exact hx.2 (Or.inr hx'.1)
  rw [hset, Finset.sum_union hd]
  have hbound : ∑ o ∈ O \ runA Q (i + 1), gain F (runA Q i) o
      ≤ (O \ runA Q (i + 1)).card • mm F Q i := by
    apply Finset.sum_le_card_nsmul
    intro o ho
    simp only [runA_succ, Finset.mem_sdiff, Finset.mem_union, not_or] at ho
    unfold mm
    split_ifs
    exact Finset.le_inf' hne _ (fun a ha => hgreedy a ha o ho.2.1 ho.2.2)
  rw [nsmul_eq_mul] at hbound
  unfold Pin Kn
  linarith

/-- **Round inequalities.** The round inequalities (a) to (d) for round `i`, in the form that
`theorem1_scalar` uses, from the parameter inequalities along the run. -/
theorem round_ineqs_run (q l : ℕ) (γ η α : ℝ) (hγ : 0 < γ)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvature F Q (q * l) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hF0 : F ∅ = 0) (hq : 0 < q) (i : ℕ) (hi : i < l) :
    -- (a)
    γ * (F O - α * Out F Q O i - In F Q O i)
      ≤ Pin F Q O i + ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) * mm F Q i ∧
    -- (b)
    η * (Pin F Q O i + Pout F Q O i) ≤ uO F Q O i + vI F Q O i ∧
    -- (c)
    vI F Q O i ≤ Pin F Q O i / γ ∧
    -- (d)
    ((q : ℝ) - (sn Q O i : ℝ)) * mm F Q i ≤ Pout F Q O i ∧
    (sn Q O i : ℝ) * mm F Q i ≤ Pin F Q O i := by
  have hdisj := hQdisj i hi
  have hne : (Q i).Nonempty := by
    rw [← Finset.card_pos, hQcard i hi]; exact hq
  have hql : q ≤ q * l := Nat.le_mul_of_pos_right q (by omega)
  -- the identity K_i - s_i = K_{i+1}
  have hK : ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) = (Kn Q O (i + 1) : ℝ) := by
    rw [Kn_succ Q O i hdisj]; push_cast; ring
  -- the split of the batch sum
  have hsplit : ∑ a ∈ Q i, gain F (runA Q i) a = Pin F Q O i + Pout F Q O i := by
    unfold Pin Pout; exact (Finset.sum_inter_add_sum_sdiff _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a)
    have hc := curv_accum_run F Q O α (q * l) l hcurv hQdisj (le_of_eq hO) i hi.le
    have hT : Disjoint (runA Q i) (O \ runA Q i) := Finset.disjoint_sdiff
    have hcardT : (O \ runA Q i).card ≤ q * l := by
      rw [← hO]; exact Finset.card_le_card Finset.sdiff_subset
    have hg := hγrat i hi (O \ runA Q i) hT hcardT
    rw [Finset.union_sdiff_self_eq_union] at hg
    have hgs := greedy_sum F Q O i hdisj (hgreedy i hi) hne
    have hFA := F_runA F Q O hF0 i
    have hmul : γ * ((1 - α) * Out F Q O i) ≤ γ * (F (runA Q i ∪ O) - F O) :=
      mul_le_mul_of_nonneg_left hc hγ.le
    rw [hK]
    nlinarith
  · -- (b)
    have hb := hηrat i hi
    rw [hsplit] at hb
    have : uO F Q O i + vI F Q O i = F (runA Q i ∪ Q i) - F (runA Q i) := by
      unfold uO vI; rw [runA_succ]; ring
    linarith
  · -- (c)
    have hdi : Disjoint (runA Q i) (Q i ∩ O) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_left hdisj.symm
    have hcard : (Q i ∩ O).card ≤ q * l := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Q i) (s₂ := O))
      rw [hQcard i hi] at this; omega
    have hc := hγrat i hi (Q i ∩ O) hdi hcard
    rw [le_div_iff₀ hγ]
    unfold vI Pin
    linarith
  · -- (d), outside part
    have h := Finset.card_nsmul_le_sum (Q i \ O) (gain F (runA Q i)) (mm F Q i)
      (fun a ha => mm_le F Q i a (Finset.sdiff_subset ha))
    rw [nsmul_eq_mul] at h
    have hcd := Finset.card_sdiff_add_card_inter (Q i) O
    rw [hQcard i hi] at hcd
    have hcast : ((Q i \ O).card : ℝ) = (q : ℝ) - (sn Q O i : ℝ) := by
      unfold sn; rw [← hcd]; push_cast; ring
    rw [hcast] at h
    unfold Pout; exact h
  · -- (d), inside part
    have h := Finset.card_nsmul_le_sum (Q i ∩ O) (gain F (runA Q i)) (mm F Q i)
      (fun a ha => mm_le F Q i a (Finset.inter_subset_left ha))
    rw [nsmul_eq_mul] at h
    unfold sn Pin; exact h

/-- **Round inequalities** from the parameters of the whole function. -/
theorem round_ineqs (q l : ℕ) (γ η α : ℝ) (hγ : 0 < γ)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hF0 : F ∅ = 0) (hq : 0 < q) (i : ℕ) (hi : i < l) :
    γ * (F O - α * Out F Q O i - In F Q O i)
      ≤ Pin F Q O i + ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) * mm F Q i ∧
    η * (Pin F Q O i + Pout F Q O i) ≤ uO F Q O i + vI F Q O i ∧
    vI F Q O i ≤ Pin F Q O i / γ ∧
    ((q : ℝ) - (sn Q O i : ℝ)) * mm F Q i ≤ Pout F Q O i ∧
    (sn Q O i : ℝ) * mm F Q i ≤ Pin F Q O i :=
  round_ineqs_run F Q O q l γ η α hγ (runSubmodRatio_of F Q (q * l) l γ hγrat)
    (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj) (runCurvature_of F Q (q * l) l α hcurv)
    hQcard hQdisj hgreedy hO hF0 hq i hi

end Lemma6

/-! ### Theorem 1 end to end -/

/-- **Theorem 1, along the run.** Batch greedy with `l` rounds of `q` items secures
`F(A_l) ≥ φ_l · F(O)` with `φ_l = (1/α)[1 - (1 - α γ η / l)^l]` (and `l · γη/l` for
`α = 0`), for every set `O` of `k = q l` items, whenever `γ`, `η` and `α` satisfy Definitions 1, 2
and 3 at the sets that the run visits (Definition 5). -/
theorem theorem1_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvature F Q (q * l) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    phi α (γ * η / l) l * F O ≤ F (runA Q l) := by
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have L6 := fun i hi => round_ineqs_run F Q O q l γ η α hγ hγrat hηrat hcurv hQcard hQdisj
    hgreedy hO hF0 hq i hi
  have hscalar := theorem1_scalar α γ η (q : ℝ) l
    (fun i => F O - α * Out F Q O i - In F Q O i) (fun i => (Kn Q O i : ℝ))
    (fun i => (sn Q O i : ℝ)) (uO F Q O) (vI F Q O) (Pin F Q O) (Pout F Q O) (mm F Q)
    hα0 hα1 hγ hγ1 hη hη1 (by exact_mod_cast hq)
    (by
      intro i _
      simp only [Out, In, Finset.sum_range_succ]
      ring)
    (by
      intro i hi
      show (Kn Q O (i + 1) : ℝ) = (Kn Q O i : ℝ) - (sn Q O i : ℝ)
      rw [Kn_succ Q O i (hQdisj i hi)]; push_cast; ring)
    (by
      intro i hi
      show ((l - i : ℕ) : ℝ) * (q : ℝ) ≤ (Kn Q O i : ℝ)
      exact_mod_cast Kn_ge Q O q l hO hQcard hQdisj i hi)
    (by
      intro i hi
      refine ⟨Nat.cast_nonneg _, ?_⟩
      show (sn Q O i : ℝ) ≤ (q : ℝ)
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Q i) (s₂ := O))
      rw [hQcard i hi] at this
      exact_mod_cast this)
    (uO_nonneg F Q O hmono) (vI_nonneg F Q O hmono) (mm_nonneg F Q hmono)
    (fun i hi => (L6 i hi).1) (fun i hi => (L6 i hi).2.1) (fun i hi => (L6 i hi).2.2.1)
    (fun i hi => (L6 i hi).2.2.2.1) (fun i hi => (L6 i hi).2.2.2.2)
  -- identify the pieces
  have hD0 : F O - α * Out F Q O 0 - In F Q O 0 = F O := by simp [Out, In]
  have hK0 : (Kn Q O 0 : ℝ) = (q : ℝ) * l := by
    simp only [Kn, runA, Finset.sdiff_empty]; rw [hO]; push_cast; ring
  have hsum : ∑ i ∈ Finset.range l, (uO F Q O i + vI F Q O i) = F (runA Q l) := by
    rw [F_runA F Q O hF0 l, Out, In, Finset.sum_add_distrib]
  rw [hD0, hK0, hsum, max_eq_right hFO] at hscalar
  have hx : (q : ℝ) * (γ * η) / ((q : ℝ) * l) = γ * η / l := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [mul_div_mul_left _ _ hq']
  rw [hx] at hscalar
  linarith

/-- **Theorem 1.** The same bound from the parameters of the whole function. The ratio `η`
is only required for batches of at most `q` items, and `γ` only for sets of at most `k`
items. -/
theorem theorem1 (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    phi α (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem1_run F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ hγrat) (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj)
    (runCurvature_of F Q (q * l) l α hcurv) hQcard hQdisj hgreedy hO

/-- The exponential form of Theorem 1, for `α > 0` and at least one round. -/
theorem theorem1_exp (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    (1 - Real.exp (-(α * (γ * η)))) / α * F O ≤ F (runA Q l) := by
  have h1 := theorem1 F Q O q l γ η α hq hγ hγ1 hη hη1 hα0.le hα1 hF0 hmono hγrat hηrat
    hcurv hQcard hQdisj hgreedy hO
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hphi : (1 - Real.exp (-(α * (γ * η)))) / α ≤ phi α (γ * η / l) l := by
    unfold phi
    split_ifs with h
    · exact absurd h hα0.ne'
    apply div_le_div_of_nonneg_right _ hα0.le
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hle : α * (γ * η) ≤ (l : ℝ) := by
      have : α * (γ * η) ≤ 1 := by
        have h1 : γ * η ≤ 1 := by nlinarith
        have h2 : 0 ≤ γ * η := mul_nonneg hγ.le hη
        nlinarith
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hb := Real.one_sub_div_pow_le_exp_neg (n := l) hle
    have e : α * (γ * η / l) = α * (γ * η) / l := by ring
    rw [e]
    linarith
  have := mul_le_mul_of_nonneg_right hphi hFO
  linarith

end WeaklyModularCurvature
