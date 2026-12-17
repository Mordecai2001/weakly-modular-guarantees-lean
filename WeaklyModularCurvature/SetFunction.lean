import WeaklyModularCurvature.Cardinality

/-! # Round-start gains, run assumptions and the overlap inequalities. -/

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

/-- Definition 2 at `S = ∅` at every `T ⊇ A_i` with at most `k` more items. -/
def RunSuperadd (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (ηs : ℝ) : Prop :=
  ∀ i < l, ∀ T, runA Q i ⊆ T → (T \ runA Q i).card ≤ k →
    ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅

lemma runSubmodRatio_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (γ : ℝ)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j) : RunSubmodRatio F Q k l γ :=
  fun i _ T hT hc => hγrat (runA Q i) T hT hc

lemma runSuperadd_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (k l : ℕ) (ηs : ℝ)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅) :
    RunSuperadd F Q k l ηs :=
  fun _ _ T _ _ => hηempty T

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

/-- **Round inequalities.** Derive (a) to (d) from the assumptions along the run. -/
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

end Lemma6

end WeaklyModularCurvature
