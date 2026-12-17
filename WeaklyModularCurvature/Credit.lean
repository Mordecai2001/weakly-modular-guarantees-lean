import WeaklyModularCurvature.CreditScalar
import WeaklyModularCurvature.OneEta

/-! # Theorems 1 and 2 from round-start gains, including the run versions. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- Run inequality (c), new form: `ρ_t(U) ≥ (1-α) ρ_t(A_i)` for `t ∈ Q_i` and every
`U ⊇ A_i` with `t ∉ U` and at most `cap` items beyond `A_i`. The theorems use
`cap = k + q - 1`. -/
def RunCurvStart (F : Finset V → ℝ) (Q : ℕ → Finset V) (cap l : ℕ) (α : ℝ) : Prop :=
  ∀ i < l, ∀ t ∈ Q i, ∀ U, runA Q i ⊆ U → t ∉ U → (U \ runA Q i).card ≤ cap →
    (1 - α) * gain F (runA Q i) t ≤ gain F U t

/-- Run inequality (d), new form: `(1-β) ρ_t(A_i) ≤ F({t}) - F(∅)` for `t ∈ Q_i`. -/
def RunInvCurvStart (F : Finset V → ℝ) (Q : ℕ → Finset V) (l : ℕ) (β : ℝ) : Prop :=
  ∀ i < l, ∀ t ∈ Q i, (1 - β) * gain F (runA Q i) t ≤ gain F ∅ t

lemma runCurvStart_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (cap l : ℕ) (α : ℝ)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j) :
    RunCurvStart F Q cap l α :=
  fun i _ t _ U hAU htU _ => hcurv (runA Q i) U t hAU htU

lemma runInvCurvStart_of (F : Finset V → ℝ) (Q : ℕ → Finset V) (l : ℕ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) : RunInvCurvStart F Q l β :=
  fun i hi t ht => hinv ∅ (runA Q i) t (Finset.empty_subset _)
    (Finset.disjoint_left.mp (hQdisj i hi) ht)

/-- `Σ_{j<i} P^out_j`, the round-start gains of the chosen items outside `O` before round `i`. -/
def PoutSum (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (i : ℕ) : ℝ :=
  ∑ j ∈ range i, Pout F Q O j

lemma PoutSum_succ (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (i : ℕ) :
    PoutSum F Q O (i + 1) = PoutSum F Q O i + Pout F Q O i := by
  simp [PoutSum, Finset.sum_range_succ]

/-- Adding the items of `T` to `U` one at a time: if each `t ∈ T` gains at least `w t` on top of
`U ∪ T'` for every `T' ⊆ T` without `t`, then `F(U ∪ T) - F(U) ≥ Σ_{t ∈ T} w t`. -/
lemma chain_sum_le (F : Finset V → ℝ) (U : Finset V) (w : V → ℝ) :
    ∀ T : Finset V, (∀ T' ⊆ T, ∀ t ∈ T, t ∉ T' → w t ≤ gain F (U ∪ T') t) →
      ∑ t ∈ T, w t ≤ F (U ∪ T) - F U := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert t T ht ih =>
    intro hc
    have ih' := ih (fun T' hT' t' ht' ht'T' =>
      hc T' (hT'.trans (Finset.subset_insert _ _)) t' (Finset.mem_insert_of_mem ht') ht'T')
    have hct := hc T (Finset.subset_insert _ _) t (Finset.mem_insert_self _ _) ht
    unfold gain at hct
    rw [Finset.sum_insert ht, Finset.union_insert]
    linarith

/-- **Lemma 4, the curvature step with round-start credit.** Under (c) with cap `k + q - 1`,
`F(A_i ∪ O) ≥ F(O) + (1-α) Σ_{j<i} P^out_j` for every `O` of at most `k` items: add the items of
`A_i \ O` to `O` in round order. -/
theorem curvature_step_credit_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (α : ℝ) (hcurv : RunCurvStart F Q (q * l + q - 1) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hO : O.card ≤ q * l) :
    ∀ i ≤ l, F O + (1 - α) * PoutSum F Q O i ≤ F (runA Q i ∪ O) := by
  intro i
  induction i with
  | zero => intro _; simp [PoutSum, runA]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hdisj := hQdisj i (by omega)
    have hc : ∑ t ∈ Q i \ O, (1 - α) * gain F (runA Q i) t
        ≤ F (runA Q i ∪ O ∪ (Q i \ O)) - F (runA Q i ∪ O) :=
      chain_sum_le F (runA Q i ∪ O) (fun t => (1 - α) * gain F (runA Q i) t) (Q i \ O)
        (fun T' hT' t ht htT' => by
          have htQ : t ∈ Q i := (Finset.mem_sdiff.mp ht).1
          have htO : t ∉ O := (Finset.mem_sdiff.mp ht).2
          have htA : t ∉ runA Q i := Finset.disjoint_left.mp hdisj htQ
          apply hcurv i (by omega) t htQ
          · exact Finset.subset_union_left.trans Finset.subset_union_left
          · simp [htA, htO, htT']
          · have hsub : (runA Q i ∪ O ∪ T') \ runA Q i ⊆ O ∪ T' := by
              intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
              tauto
            have hT'sub : T' ⊆ (Q i).erase t := by
              intro x hx
              refine Finset.mem_erase.mpr ⟨fun h => htT' (h ▸ hx), ?_⟩
              exact (Finset.mem_sdiff.mp (hT' hx)).1
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_union_le O T'
            have h3 := Finset.card_le_card hT'sub
            rw [Finset.card_erase_of_mem htQ, hQcard i (by omega)] at h3
            have hq1 : 1 ≤ q := by
              have := Finset.card_pos.mpr ⟨t, htQ⟩
              rw [hQcard i (by omega)] at this
              omega
            omega)
    have e2 : runA Q i ∪ O ∪ (Q i \ O) = runA Q (i + 1) ∪ O := by
      rw [runA_succ]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [e2, ← Finset.mul_sum] at hc
    rw [PoutSum_succ]
    unfold Pout
    have e3 : (1 - α) * (PoutSum F Q O i + ∑ a ∈ Q i \ O, gain F (runA Q i) a)
        = (1 - α) * PoutSum F Q O i + (1 - α) * ∑ a ∈ Q i \ O, gain F (runA Q i) a := by ring
    linarith

/-- `(1-β) Σ_{j<i} P^out_j ≤ Σ_{a ∈ A_i \ O} F({a})`, from (d). -/
lemma inv_accum_start (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (β : ℝ) (l : ℕ)
    (hinv : RunInvCurvStart F Q l β) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    ∀ i ≤ l, (1 - β) * PoutSum F Q O i ≤ ∑ a ∈ runA Q i \ O, gain F ∅ a := by
  intro i
  induction i with
  | zero => intro _; simp [PoutSum, runA]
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
    have hc : (1 - β) * Pout F Q O i ≤ ∑ a ∈ Q i \ O, gain F ∅ a := by
      unfold Pout; rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun t ht => hinv i (by omega) t (Finset.mem_sdiff.mp ht).1)
    rw [PoutSum_succ]
    have e : (1 - β) * (PoutSum F Q O i + Pout F Q O i)
        = (1 - β) * PoutSum F Q O i + (1 - β) * Pout F Q O i := by ring
    linarith

/-- **Lemma 5, the superadditivity step with round-start credit.** Under (a) in round 1,
(d) and (e): `F(A_i ∪ O) ≥ γη F(O) + η(1-β) Σ_{j<i} P^out_j`. -/
theorem superadd_step_credit_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η β : ℝ) (hη : 0 ≤ η) (hF0 : F ∅ = 0)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηempty : RunSuperadd F Q (q * l) l η)
    (hinv : RunInvCurvStart F Q l β) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hO : O.card ≤ q * l) (i : ℕ) (hi : i < l) :
    γ * η * F O + η * (1 - β) * PoutSum F Q O i ≤ F (runA Q i ∪ O) := by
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
  have hinvA := inv_accum_start F Q O β l hinv hQdisj i hi.le
  have h1 : η * (γ * F O) ≤ η * ∑ j ∈ O, gain F ∅ j := mul_le_mul_of_nonneg_left hγO hη
  have h2 : η * ((1 - β) * PoutSum F Q O i) ≤ η * ∑ j ∈ runA Q i \ O, gain F ∅ j :=
    mul_le_mul_of_nonneg_left hinvA hη
  nlinarith

/-- (b) and (d) of Lemma B.3: `R_i ≥ η(P^in_i + P^out_i)`, `P^out_i ≥ (q - s_i) m_i` and
`P^in_i ≥ s_i m_i`. -/
lemma round_basic_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (i : ℕ) (hi : i < l) :
    η * (Pin F Q O i + Pout F Q O i) ≤ F (runA Q (i + 1)) - F (runA Q i) ∧
    ((q : ℝ) - (sn Q O i : ℝ)) * mm F Q i ≤ Pout F Q O i ∧
    (sn Q O i : ℝ) * mm F Q i ≤ Pin F Q O i := by
  -- (b) and (d) do not use the curvature, so take `α = 1` in `round_ineqs_run`
  have hcurv1 : RunCurvature F Q (q * l) l 1 := by
    intro _ _ t _ S U _ _ _ _ _; rw [sub_self, zero_mul]; exact gain_nonneg F hmono U t
  obtain ⟨-, hb, -, hdout, hdin⟩ := round_ineqs_run F Q O q l γ η 1 hγ hγrat hηrat hcurv1
    hQcard hQdisj hgreedy hO hF0 hq i hi
  have hR : uO F Q O i + vI F Q O i = F (runA Q (i + 1)) - F (runA Q i) := by
    unfold uO vI; ring
  exact ⟨by linarith, hdout, hdin⟩

/-- The upper bound in Lemma B.3 (a): `γ ρ_{O \ A_i}(A_i) ≤ X_i = P^in_i + (K_i - s_i) m_i`. -/
lemma gap_upper_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ) (γ : ℝ)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hQne : ∀ i < l, (Q i).Nonempty) (hO : O.card = q * l) (i : ℕ) (hi : i < l) :
    γ * (F (runA Q i ∪ O) - F (runA Q i))
      ≤ Pin F Q O i + ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) * mm F Q i := by
  have hdisj := hQdisj i hi
  have hK : ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) = (Kn Q O (i + 1) : ℝ) := by
    rw [Kn_succ Q O i hdisj]; push_cast; ring
  rw [hK]
  have hT : Disjoint (runA Q i) (O \ runA Q i) := Finset.disjoint_sdiff
  have hcardT : (O \ runA Q i).card ≤ q * l := by
    rw [← hO]; exact Finset.card_le_card Finset.sdiff_subset
  have hg := hγrat i hi (O \ runA Q i) hT hcardT
  rw [Finset.union_sdiff_self_eq_union] at hg
  have hgs := greedy_sum F Q O i hdisj (hgreedy i hi) (hQne i hi)
  linarith

/-- **Lemma B.3, round inequalities.** Under (a) and (b) and the inequality of Lemma B.2 for
`(τ, λ)`, the gap `D_i = τ F(O) - F(A_i) + λ Σ_{j<i} P^out_j` satisfies `γ D_i ≤ X_i`, and
`R_i ≥ η(P^in_i + P^out_i)`, `P^out_i ≥ (q - s_i) m_i`, `P^in_i ≥ s_i m_i`. -/
theorem round_ineqs_credit_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η τ lam : ℝ) (hq : 0 < q) (hγ : 0 < γ)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l)
    (hgap : ∀ i < l, τ * F O + lam * PoutSum F Q O i ≤ F (runA Q i ∪ O)) (i : ℕ) (hi : i < l) :
    γ * (τ * F O - F (runA Q i) + lam * PoutSum F Q O i)
      ≤ Pin F Q O i + ((Kn Q O i : ℝ) - (sn Q O i : ℝ)) * mm F Q i ∧
    η * (Pin F Q O i + Pout F Q O i) ≤ F (runA Q (i + 1)) - F (runA Q i) ∧
    ((q : ℝ) - (sn Q O i : ℝ)) * mm F Q i ≤ Pout F Q O i ∧
    (sn Q O i : ℝ) * mm F Q i ≤ Pin F Q O i := by
  have hQne : ∀ i < l, (Q i).Nonempty := fun i hi => by
    rw [← Finset.card_pos, hQcard i hi]; exact hq
  have hu := gap_upper_run F Q O q l γ hγrat hQdisj hgreedy hQne hO i hi
  have hg := hgap i hi
  obtain ⟨hb, hd1, hd2⟩ := round_basic_run F Q O q l γ η hq hγ hF0 hmono hγrat hηrat hQcard
    hQdisj hgreedy hO i hi
  refine ⟨?_, hb, hd1, hd2⟩
  have : γ * (τ * F O - F (runA Q i) + lam * PoutSum F Q O i)
      ≤ γ * (F (runA Q i ∪ O) - F (runA Q i)) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.le
  linarith

/-- `0 ≤ γη/l ≤ 1`. -/
lemma step_bounds (γ η : ℝ) (l : ℕ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ γ * η / l ∧ γ * η / l ≤ 1 := by
  refine ⟨div_nonneg (mul_nonneg hγ hη) (Nat.cast_nonneg l), ?_⟩
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp
  · have hl : (1 : ℝ) ≤ l := by exact_mod_cast h
    rw [div_le_one (by linarith)]
    nlinarith

/-- **Lemma B.1.** Let `(τ, λ)` satisfy the inequality of Lemma B.2 in every round, and let
`c ∈ [0, 1]` with `η(1 - c) ≤ λ` (for `c = 1 - λ/η` this is an equality). Under (a) and (b),
every run of batch greedy secures `F(A_l) ≥ (τ/c)[1 - (1 - cγη/l)^l] F(O)`, read as
`τγη F(O)` when `c = 0`. -/
theorem gap_bound_credit_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η τ c lam : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hlam : η * (1 - c) ≤ lam)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l)
    (hgap : ∀ i < l, τ * F O + lam * PoutSum F Q O i ≤ F (runA Q i ∪ O)) :
    phi c (γ * η / l) l * (τ * F O) ≤ F (runA Q l) := by
  have L := fun i hi => round_ineqs_credit_run F Q O q l γ η τ lam hq hγ hF0 hmono hγrat hηrat
    hQcard hQdisj hgreedy hO hgap i hi
  have hs := gap_credit_scalar c lam γ η (q : ℝ) l
    (fun i => τ * F O - F (runA Q i) + lam * PoutSum F Q O i) (fun i => (Kn Q O i : ℝ))
    (fun i => (sn Q O i : ℝ)) (fun i => F (runA Q (i + 1)) - F (runA Q i))
    (Pin F Q O) (Pout F Q O) (mm F Q) hc0 hc1 hγ hγ1 hη hη1 (by exact_mod_cast hq) hlam
    (by intro i _; simp only [PoutSum_succ]; ring)
    (by simp only [Kn, runA, Finset.sdiff_empty]; rw [hO]; push_cast; ring)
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
    (by
      intro i _
      show 0 ≤ F (runA Q (i + 1)) - F (runA Q i)
      have := hmono (runA Q i) (runA Q (i + 1))
        (by rw [runA_succ]; exact Finset.subset_union_left)
      linarith)
    (fun i _ => mm_nonneg F Q hmono i)
    (fun i hi => (L i hi).1) (fun i hi => (L i hi).2.1) (fun i hi => (L i hi).2.2.1)
    (fun i hi => (L i hi).2.2.2)
  have hD0 : τ * F O - F (runA Q 0) + lam * PoutSum F Q O 0 = τ * F O := by
    simp [PoutSum, runA, hF0]
  have hsum : ∑ i ∈ Finset.range l, (F (runA Q (i + 1)) - F (runA Q i)) = F (runA Q l) := by
    have := Finset.sum_range_sub (fun i => F (runA Q i)) l
    rw [this, show runA Q 0 = (∅ : Finset V) from rfl, hF0, sub_zero]
  rw [hD0, hsum] at hs
  obtain ⟨hx0, hx1⟩ := step_bounds γ η l hγ.le hγ1 hη hη1
  have hφ0 : 0 ≤ phi c (γ * η / l) l := (phi_bounds c _ l hc0 hx0 (by nlinarith)).1
  have := mul_le_mul_of_nonneg_left (le_max_right 0 (τ * F O)) hφ0
  linarith

/-- With `1 - α ≤ η ≤ 1`... the constant `a = 1 - (1-α)/η` lies in `[0, 1]` and
`η(1 - a) = 1 - α`. In Lean `x/0 = 0`, so `η = 0` forces `α = 1` and `a = 1`. -/
lemma credit_a_facts (α η : ℝ) (hα1 : α ≤ 1) (hαη : 1 - α ≤ η) :
    0 ≤ 1 - (1 - α) / η ∧ 1 - (1 - α) / η ≤ 1 ∧ η * (1 - (1 - (1 - α) / η)) = 1 - α := by
  rcases eq_or_lt_of_le (show 0 ≤ η by linarith) with h | h
  · rw [← h] at hαη ⊢
    have : α = 1 := by linarith
    subst this; simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one h]; exact hαη
    · have : 0 ≤ (1 - α) / η := div_nonneg (by linarith) h.le
      linarith
    · field_simp; ring

/-- **Theorem 1, along the run.** Let `0 < γ ≤ 1`, `0 ≤ α ≤ 1` and `1 - α ≤ η ≤ 1`, and put
`a = 1 - (1-α)/η`. Under the run inequalities (a), (b) and (c) (cap `k + q - 1`), every run of
batch greedy secures `F(A_l) ≥ (1/a)[1 - (1 - aγη/l)^l] F(O)`, read as `γη F(O)` when `a = 0`,
for every set `O` of `k = q l` items. -/
theorem theorem1_credit_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvStart F Q (q * l + q - 1) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    phi (1 - (1 - α) / η) (γ * η / l) l * F O ≤ F (runA Q l) := by
  obtain ⟨ha0, ha1, ha⟩ := credit_a_facts α η hα1 hαη
  have h := gap_bound_credit_run F Q O q l γ η 1 (1 - (1 - α) / η) (1 - α) hq hγ hγ1
    (by linarith) hη1 ha0 ha1 (le_of_eq ha) hF0 hmono hγrat hηrat hQcard hQdisj hgreedy hO
    (fun i hi => by
      have := curvature_step_credit_run F Q O q l α hcurv hQcard hQdisj (le_of_eq hO) i hi.le
      linarith)
  rwa [one_mul] at h

/-- **Theorem 1 along the run, exponential form**: `F(A_l) ≥ (1/a)(1 - e^{-aγη}) F(O)`, which is
`γη F(O)` when `a = 0`. -/
theorem theorem1_credit_run_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η α : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvStart F Q (q * l + q - 1) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    Phi (1 - (1 - α) / η) (γ * η) * F O ≤ F (runA Q l) := by
  have h := theorem1_credit_run F Q O q l γ η α hq hγ hγ1 hη1 hα1 hαη hF0 hmono hγrat
    hηrat hcurv hQcard hQdisj hgreedy hO
  obtain ⟨ha0, ha1, -⟩ := credit_a_facts α η hα1 hαη
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hp := Phi_le_phi (1 - (1 - α) / η) (γ * η) l ha0 ha1 (by nlinarith) hl
  nlinarith

/-- **Theorem 1**, from the parameters of the whole function: Definition 1 for all disjoint
`S` and `T`, Definition 2 for all disjoint `S` and `T` (`SupermodRatioAll`), and Definition 3. -/
theorem theorem1_credit (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγall : ∀ S T, Disjoint S T → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    phi (1 - (1 - α) / η) (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem1_credit_run F Q O q l γ η α hq hγ hγ1 hη1 hα1 hαη hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ (fun S T h _ => hγall S T h))
    (fun i hi => hηall (runA Q i) (Q i) (hQdisj i hi).symm)
    (runCurvStart_of F Q _ l α hcurv) hQcard hQdisj hgreedy hO

/-- **Theorem 1, exponential form**, from the parameters of the whole function. -/
theorem theorem1_credit_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγall : ∀ S T, Disjoint S T → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    Phi (1 - (1 - α) / η) (γ * η) * F O ≤ F (runA Q l) :=
  theorem1_credit_run_Phi F Q O q l γ η α hq hl hγ hγ1 hη1 hα1 hαη hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ (fun S T h _ => hγall S T h))
    (fun i hi => hηall (runA Q i) (Q i) (hQdisj i hi).symm)
    (runCurvStart_of F Q _ l α hcurv) hQcard hQdisj hgreedy hO

/-- **(c) implies (b) with `η₀ = 1 - α + α/q`.** List the batch with its largest round-start
gain `t₁` first. Every later item `t` is added to `U = A_i ∪ {t₁, …}` with `t ∉ U` and at most
`q - 1` items beyond `A_i`, so it gains at least `(1-α) ρ_t(A_i)`, and `ρ_{t₁}(A_i) ≥ P/q`. -/
theorem supermod_floor_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (q l cap : ℕ) (α : ℝ)
    (hα0 : 0 ≤ α) (hq : 0 < q) (hcap : q - 1 ≤ cap) (hcurv : RunCurvStart F Q cap l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    RunSupermodRatio F Q l (1 - α + α / q) := by
  intro i hi
  have hdisj := hQdisj i hi
  have hne : (Q i).Nonempty := by rw [← Finset.card_pos, hQcard i hi]; exact hq
  obtain ⟨t1, ht1, hmax⟩ := Finset.exists_max_image (Q i) (gain F (runA Q i)) hne
  have hPq : ∑ j ∈ Q i, gain F (runA Q i) j ≤ q * gain F (runA Q i) t1 := by
    have := Finset.sum_le_card_nsmul (Q i) (gain F (runA Q i)) (gain F (runA Q i) t1) hmax
    rw [hQcard i hi, nsmul_eq_mul] at this; exact this
  have hsplit : gain F (runA Q i) t1 + ∑ j ∈ (Q i).erase t1, gain F (runA Q i) j
      = ∑ j ∈ Q i, gain F (runA Q i) j := Finset.add_sum_erase _ _ ht1
  have hchain : ∑ t ∈ (Q i).erase t1, (1 - α) * gain F (runA Q i) t
      ≤ F (insert t1 (runA Q i) ∪ (Q i).erase t1) - F (insert t1 (runA Q i)) :=
    chain_sum_le F (insert t1 (runA Q i)) (fun t => (1 - α) * gain F (runA Q i) t)
      ((Q i).erase t1) (fun T' hT' t ht htT' => by
        have htQ : t ∈ Q i := Finset.mem_of_mem_erase ht
        have ht1t : t ≠ t1 := Finset.ne_of_mem_erase ht
        have htA : t ∉ runA Q i := Finset.disjoint_left.mp hdisj htQ
        apply hcurv i hi t htQ
        · exact (Finset.subset_insert t1 _).trans Finset.subset_union_left
        · simp [ht1t, htA, htT']
        · have hsub : (insert t1 (runA Q i) ∪ T') \ runA Q i ⊆ (Q i).erase t := by
            intro y hy
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hy
            rcases hy with ⟨(hy1 | hyA) | hyT, hyA'⟩
            · subst hy1; exact Finset.mem_erase.mpr ⟨fun h => ht1t h.symm, ht1⟩
            · exact absurd hyA hyA'
            · exact Finset.mem_erase.mpr ⟨fun h => htT' (h ▸ hyT),
                Finset.mem_of_mem_erase (hT' hyT)⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem htQ, hQcard i hi] at this
          omega)
  have hU : insert t1 (runA Q i) ∪ (Q i).erase t1 = runA Q i ∪ Q i := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((h | h) | ⟨-, h⟩)
      · exact Or.inr (h ▸ ht1)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · by_cases hy : y = t1
        · exact Or.inl (Or.inl hy)
        · exact Or.inr ⟨hy, h⟩
  rw [hU, ← Finset.mul_sum] at hchain
  have hg1 : gain F (runA Q i) t1 = F (insert t1 (runA Q i)) - F (runA Q i) := rfl
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hPdiv : (∑ j ∈ Q i, gain F (runA Q i) j) / q ≤ gain F (runA Q i) t1 := by
    rw [div_le_iff₀ hqpos]; linarith
  have hαP : α * ((∑ j ∈ Q i, gain F (runA Q i) j) / q) ≤ α * gain F (runA Q i) t1 :=
    mul_le_mul_of_nonneg_left hPdiv hα0
  have e1 : (1 - α + α / q) * ∑ j ∈ Q i, gain F (runA Q i) j
      = (1 - α) * ∑ j ∈ Q i, gain F (runA Q i) j
        + α * ((∑ j ∈ Q i, gain F (runA Q i) j) / q) := by ring
  have e2 : (1 - α) * ∑ j ∈ Q i, gain F (runA Q i) j
      = (1 - α) * gain F (runA Q i) t1
        + (1 - α) * ∑ j ∈ (Q i).erase t1, gain F (runA Q i) j := by rw [← hsplit]; ring
  linarith

/-- **Theorem 2, along the run.** Let `0 < γ ≤ 1`, `0 ≤ η ≤ 1` and `0 ≤ β ≤ 1`, and put
`x = γη`. Under the run inequalities (a), (b), (d) and (e), every run of batch greedy secures
`F(A_l) ≥ (x/β)[1 - (1 - βx/l)^l] F(O)`, read as `x² F(O)` when `β = 0`. -/
theorem theorem2_credit_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l η) (hinv : RunInvCurvStart F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * phi β (γ * η / l) l * F O ≤ F (runA Q l) := by
  have h := gap_bound_credit_run F Q O q l γ η (γ * η) β (η * (1 - β)) hq hγ hγ1 hη hη1
    hβ0 hβ1 le_rfl hF0 hmono hγrat hηrat hQcard hQdisj hgreedy hO
    (fun i hi => by
      have := superadd_step_credit_run F Q O q l γ η β hη hF0 hγrat hηempty hinv hQdisj
        (le_of_eq hO) i hi
      linarith)
  linarith

/-- **Theorem 2 along the run, exponential form**: `F(A_l) ≥ (x/β)(1 - e^{-βx}) F(O)`, which is
`x² F(O)` when `β = 0`. -/
theorem theorem2_credit_run_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l η) (hinv : RunInvCurvStart F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * Phi β (γ * η) * F O ≤ F (runA Q l) := by
  have h := theorem2_credit_run F Q O q l γ η β hq hγ hγ1 hη hη1 hβ0 hβ1 hF0 hmono hγrat hηrat
    hηempty hinv hQcard hQdisj hgreedy hO
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hp := Phi_le_phi β (γ * η) l hβ0 hβ1 (by nlinarith) hl
  have hx : 0 ≤ γ * η := mul_nonneg hγ.le hη
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hFO) hx
  nlinarith

/-- **Theorem 2**, from the parameters of the whole function: Definition 1 for all disjoint
`S` and `T`, Definition 2 for all disjoint `S` and `T`, and Definition 4. -/
theorem theorem2_credit (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγall : ∀ S T, Disjoint S T → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * phi β (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem2_credit_run F Q O q l γ η β hq hγ hγ1 hη hη1 hβ0 hβ1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ (fun S T h _ => hγall S T h))
    (fun i hi => hηall (runA Q i) (Q i) (hQdisj i hi).symm)
    (runSuperadd_of F Q (q * l) l η (fun T => hηall ∅ T (Finset.disjoint_empty_left T)))
    (runInvCurvStart_of F Q l β hinv hQdisj) hQcard hQdisj hgreedy hO

/-- **Theorem 2, exponential form**, from the parameters of the whole function. -/
theorem theorem2_credit_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγall : ∀ S T, Disjoint S T → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * Phi β (γ * η) * F O ≤ F (runA Q l) :=
  theorem2_credit_run_Phi F Q O q l γ η β hq hl hγ hγ1 hη hη1 hβ0 hβ1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ (fun S T h _ => hγall S T h))
    (fun i hi => hηall (runA Q i) (Q i) (hQdisj i hi).symm)
    (runSuperadd_of F Q (q * l) l η (fun T => hηall ∅ T (Finset.disjoint_empty_left T)))
    (runInvCurvStart_of F Q l β hinv hQdisj) hQcard hQdisj hgreedy hO

end WeaklyModularCurvature
