import WeaklyModularCurvature.SetFunction

/-!
# The second pair: inverse curvature and superadditivity

Round inequality (a) of Lemma B.3 for the pair `(γ η_∅, 1 - η_∅(1-β))` of Theorem 2, from the
inverse curvature (Definition 4), the superadditivity ratio (Definition 2 at `S = ∅`) and
Definition 1. Here `ηs` is `η_∅` and `η` is `η_q`.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- Definition 4 item by item: `(1-β)(F(S ∪ T) - F(S)) ≤ Σ_{j ∈ T} ρ_j(R_j)` for `T` disjoint from
`S` and bases `R_j ⊆ S`. -/
lemma set_inv_curv_gen (F : Finset V → ℝ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j) :
    ∀ (T S : Finset V) (R : V → Finset V), Disjoint T S → (∀ j ∈ T, R j ⊆ S) →
      (1 - β) * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F (R j) j := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro S R _ _; simp
  | insert t T ht ih =>
    intro S R hdisj hR
    have hdT : Disjoint T S := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdisj
    have htS : t ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
    have ih' := ih S R hdT (fun j hj => hR j (Finset.mem_insert_of_mem hj))
    have hc := hinv (R t) (S ∪ T) t
      ((hR t (Finset.mem_insert_self _ _)).trans Finset.subset_union_left)
      (by simp [htS, ht])
    unfold gain at hc
    rw [Finset.union_insert, Finset.sum_insert ht]
    unfold gain
    unfold gain at ih'
    have key : (1 - β) * (F (insert t (S ∪ T)) - F S)
        = (1 - β) * (F (insert t (S ∪ T)) - F (S ∪ T)) + (1 - β) * (F (S ∪ T) - F S) := by ring
    linarith

/-- The case of Definition 4 with every base empty. -/
lemma set_inv_curv (F : Finset V → ℝ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (T S : Finset V) (hdisj : Disjoint T S) :
    (1 - β) * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F ∅ j :=
  set_inv_curv_gen F β hinv T S (fun _ => ∅) hdisj (fun _ _ => Finset.empty_subset _)

/-- Definition 4 with the empty base, needed only at the sets `S ∪ T'` for `T' ⊆ T`:
then `(1-β)(F(S ∪ T) - F(S)) ≤ Σ_{j ∈ T} ρ_j(∅)`. -/
lemma set_inv_curv_run (F : Finset V → ℝ) (β : ℝ) (S : Finset V) :
    ∀ T : Finset V,
      (∀ T' ⊆ T, ∀ t ∈ T, t ∉ T' → (1 - β) * gain F (S ∪ T') t ≤ gain F ∅ t) →
      (1 - β) * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F ∅ j := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert t T ht ih =>
    intro hc
    have ih' := ih (fun T' hT' t' ht' ht'T' =>
      hc T' (hT'.trans (Finset.subset_insert _ _)) t' (Finset.mem_insert_of_mem ht') ht'T')
    have hct := hc T (Finset.subset_insert _ _) t (Finset.mem_insert_self _ _) ht
    unfold gain at hct
    rw [Finset.union_insert, Finset.sum_insert ht]
    unfold gain
    unfold gain at ih'
    have key : (1 - β) * (F (insert t (S ∪ T)) - F S)
        = (1 - β) * (F (insert t (S ∪ T)) - F (S ∪ T)) + (1 - β) * (F (S ∪ T) - F S) := by ring
    linarith

/-- `(1-β) Out_i ≤ Σ_{a ∈ A_i \ O} ρ_a(∅)`, from Definition 4 along the run. -/
lemma inv_accum_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (β : ℝ) (l : ℕ)
    (hinv : RunInvCurvature F Q l β) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    ∀ i ≤ l, (1 - β) * Out F Q O i ≤ ∑ a ∈ runA Q i \ O, gain F ∅ a := by
  intro i
  induction i with
  | zero => intro _; simp [Out, runA]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hdisj := hQdisj i (by omega)
    have hset : runA Q (i + 1) \ O = (runA Q i \ O) ∪ (Q i \ O) := by
      rw [runA_succ, Finset.union_sdiff_distrib]
    have hd : Disjoint (runA Q i \ O) (Q i \ O) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj.symm)
    rw [hset, Finset.sum_union hd]
    have hc := set_inv_curv_run F β (runA Q i ∪ (Q i ∩ O)) (Q i \ O)
      (fun T' hT' t ht htT' => by
        have htQ : t ∈ Q i := (Finset.mem_sdiff.mp ht).1
        have htO : t ∉ O := (Finset.mem_sdiff.mp ht).2
        have htA : t ∉ runA Q i := Finset.disjoint_left.mp hdisj htQ
        apply hinv i (by omega) t htQ
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · apply Finset.union_subset (Finset.union_subset_union le_rfl Finset.inter_subset_left)
          exact (hT'.trans Finset.sdiff_subset).trans Finset.subset_union_right
        · simp [htA, htO, htT'])
    have e1 : runA Q i ∪ (Q i ∩ O) ∪ (Q i \ O) = runA Q (i + 1) := by
      rw [runA_succ]
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e1] at hc
    have hOut : Out F Q O (i + 1) = Out F Q O i + uO F Q O i := by
      simp [Out, Finset.sum_range_succ]
    rw [hOut]
    unfold uO
    have key : (1 - β) * (Out F Q O i + (F (runA Q (i + 1)) - F (runA Q i ∪ (Q i ∩ O))))
        = (1 - β) * Out F Q O i
          + (1 - β) * (F (runA Q (i + 1)) - F (runA Q i ∪ (Q i ∩ O))) := by ring
    linarith

/-- `(1-β) Out_i ≤ Σ_{a ∈ A_i \ O} ρ_a(∅)`. -/
lemma inv_accum (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (l : ℕ) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    ∀ i ≤ l, (1 - β) * Out F Q O i ≤ ∑ a ∈ runA Q i \ O, gain F ∅ a :=
  inv_accum_run F Q O β l (runInvCurvature_of F Q l β hinv) hQdisj

/-- The lower bound on `F(A ∪ O)` in the proof of (a'):
`F(A_i ∪ O) ≥ γ ηs F(O) + ηs (1-β) Out_i`. -/
lemma superadd_bound (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k l : ℕ)
    (γ ηs β : ℝ) (hηs : 0 ≤ ηs) (hF0 : F ∅ = 0)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) (hO : O.card ≤ k) (i : ℕ) (hi : i ≤ l) :
    γ * ηs * F O + ηs * (1 - β) * Out F Q O i ≤ F (runA Q i ∪ O) := by
  have hE := hηempty (runA Q i ∪ O)
  rw [Finset.empty_union, hF0, sub_zero] at hE
  have hsplitAO : ∑ j ∈ runA Q i ∪ O, gain F ∅ j
      = ∑ j ∈ O, gain F ∅ j + ∑ j ∈ runA Q i \ O, gain F ∅ j := by
    rw [show runA Q i ∪ O = O ∪ (runA Q i \ O) by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]]
    exact Finset.sum_union Finset.disjoint_sdiff
  rw [hsplitAO] at hE
  have hγO := hγrat ∅ O (Finset.disjoint_empty_left _) hO
  rw [Finset.empty_union, hF0, sub_zero] at hγO
  have hinvA := inv_accum F Q O β hinv l hQdisj i hi
  have h1 : ηs * (γ * F O) ≤ ηs * ∑ j ∈ O, gain F ∅ j := mul_le_mul_of_nonneg_left hγO hηs
  have h2 : ηs * ((1 - β) * Out F Q O i) ≤ ηs * ∑ j ∈ runA Q i \ O, gain F ∅ j :=
    mul_le_mul_of_nonneg_left hinvA hηs
  nlinarith

/-- The lower bound on `F(A ∪ O)` in the proof of (a'), from Definitions 1 and 4 and from
Definition 2 at `S = ∅` along the run: `F(A_i ∪ O) ≥ γ ηs F(O) + ηs (1-β) Out_i`. -/
lemma superadd_bound_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k l : ℕ)
    (γ ηs β : ℝ) (hηs : 0 ≤ ηs) (hF0 : F ∅ = 0)
    (hγrat : RunSubmodRatio F Q k l γ) (hηempty : RunSuperadd F Q k l ηs)
    (hinv : RunInvCurvature F Q l β)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) (hO : O.card ≤ k) (i : ℕ) (hi : i < l) :
    γ * ηs * F O + ηs * (1 - β) * Out F Q O i ≤ F (runA Q i ∪ O) := by
  have hE := hηempty i hi (runA Q i ∪ O) Finset.subset_union_left
    (le_trans (Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx; tauto)) hO)
  rw [Finset.empty_union, hF0, sub_zero] at hE
  have hsplitAO : ∑ j ∈ runA Q i ∪ O, gain F ∅ j
      = ∑ j ∈ O, gain F ∅ j + ∑ j ∈ runA Q i \ O, gain F ∅ j := by
    rw [show runA Q i ∪ O = O ∪ (runA Q i \ O) by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]]
    exact Finset.sum_union Finset.disjoint_sdiff
  rw [hsplitAO] at hE
  have h0 : runA Q 0 = (∅ : Finset V) := rfl
  have hγO := hγrat 0 (by omega) O (by rw [h0]; exact Finset.disjoint_empty_left _) hO
  rw [h0, Finset.empty_union, hF0, sub_zero] at hγO
  have hinvA := inv_accum_run F Q O β l hinv hQdisj i hi.le
  have h1 : ηs * (γ * F O) ≤ ηs * ∑ j ∈ O, gain F ∅ j := mul_le_mul_of_nonneg_left hγO hηs
  have h2 : ηs * ((1 - β) * Out F Q O i) ≤ ηs * ∑ j ∈ runA Q i \ O, gain F ∅ j :=
    mul_le_mul_of_nonneg_left hinvA hηs
  nlinarith

/-- **Round inequality (a), second pair, along the run.** `γ ηs F(O) ≤ κ Out_i + In_i + X_i/γ`
with `κ = 1 - ηs(1-β)`, in the form `γ D₂ ≤ X_i`. -/
theorem round_ineq_aprime_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ ηs β : ℝ) (hγ : 0 < γ) (hηs : 0 ≤ ηs) (hF0 : F ∅ = 0)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηempty : RunSuperadd F Q (q * l) l ηs)
    (hinv : RunInvCurvature F Q l β)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hQne : ∀ i < l, (Q i).Nonempty)
    (hO : O.card = q * l) (i : ℕ) (hi : i < l) :
    γ * (γ * ηs * F O - (1 - ηs * (1 - β)) * Out F Q O i - In F Q O i)
      ≤ Pin F Q O i + ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) * mm F Q i := by
  have hdisj := hQdisj i hi
  have hK : ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) = (Kn Q O (i + 1) : ℝ) := by
    rw [Kn_succ Q O i hdisj]; push_cast; ring
  rw [hK]
  have h3 := superadd_bound_run F Q O (q * l) l γ ηs β hηs hF0 hγrat hηempty hinv hQdisj
    (le_of_eq hO) i hi
  -- F(A ∪ O) - F(A) ≤ X/γ
  have hT : Disjoint (runA Q i) (O \ runA Q i) := Finset.disjoint_sdiff
  have hcardT : (O \ runA Q i).card ≤ q * l := by
    rw [← hO]; exact Finset.card_le_card Finset.sdiff_subset
  have hg := hγrat i hi (O \ runA Q i) hT hcardT
  rw [Finset.union_sdiff_self_eq_union] at hg
  have hgs := greedy_sum F Q O i hdisj (hgreedy i hi) (hQne i hi)
  have hFA := F_runA F Q O hF0 i
  have h4 : γ * (γ * ηs * F O + ηs * (1 - β) * Out F Q O i) ≤ γ * F (runA Q i ∪ O) :=
    mul_le_mul_of_nonneg_left h3 hγ.le
  nlinarith

/-- **Round inequality (a), second pair**, from the parameters of the whole function. -/
theorem round_ineq_aprime (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ ηs β : ℝ) (hγ : 0 < γ) (hηs : 0 ≤ ηs) (hF0 : F ∅ = 0)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hQne : ∀ i < l, (Q i).Nonempty)
    (hO : O.card = q * l) (i : ℕ) (hi : i < l) :
    γ * (γ * ηs * F O - (1 - ηs * (1 - β)) * Out F Q O i - In F Q O i)
      ≤ Pin F Q O i + ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) * mm F Q i :=
  round_ineq_aprime_run F Q O q l γ ηs β hγ hηs hF0 (runSubmodRatio_of F Q (q * l) l γ hγrat)
    (runSuperadd_of F Q (q * l) l ηs hηempty) (runInvCurvature_of F Q l β hinv) hQdisj hgreedy
    hQne hO i hi

end WeaklyModularCurvature
