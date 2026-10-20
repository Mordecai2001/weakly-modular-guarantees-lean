import WeaklyModularCurvature.Corollaries

/-!
# Weakly modular and weakly DR-modular functions (Section 2 of the paper)

The two set-level ratios give the weakly modular functions of Sakaue (AISTATS 2020). The
two item-level conditions give the weakly DR-modular functions of El Halabi and Jegelka
(ICML 2020, Def. 1). For `S ⊆ U` and `j ∉ U`:

* `a`-weakly DR-submodular: `F(j | S) ≥ a · F(j | U)`,
* `b`-weakly DR-supermodular: `F(j | U) ≥ b · F(j | S)`.

The inverse generalized curvature `β` (Definition 4) is `a = 1 - β`, and the generalized curvature
`α` (Definition 3) is `b = 1 - α`. This file proves the facts that Section 2 states:

* the curvature hypotheses of the main theorems are exactly the DR conditions,
* the DR conditions imply the ratios with the same constants, so weakly DR-modular
  implies weakly modular,
* for exact submodularity (and supermodularity) the set form and the per-item form are
  equivalent, which is why the qualifier DR matters only for the relaxations,
* `F` is modular exactly when `α = β = 0`.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-! ### The classes -/

/-- The submodularity ratio `γ` for sets of at most `k` items (Definition 1), the set form. -/
def SubmodRatio (F : Finset V → ℝ) (γ : ℝ) (k : ℕ) : Prop :=
  ∀ S T, Disjoint S T → T.card ≤ k → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j

/-- The supermodularity ratio `η` for sets of at most `q` items (Definition 2). -/
def SupermodRatio (F : Finset V → ℝ) (η : ℝ) (q : ℕ) : Prop :=
  ∀ S T, Disjoint S T → T.card ≤ q → η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S

/-- The superadditivity ratio `η_∅` (`η_{∅,|V|}` in Section 2.2 of the paper):
`η_∅ Σ_{j ∈ T} F({j}) ≤ F(T)` for every `T`, written with the gains at `∅`. -/
def SuperaddRatio (F : Finset V → ℝ) (e : ℝ) : Prop :=
  ∀ T : Finset V, e * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅

/-- **Weakly modular** (Sakaue): both ratios are positive. -/
def WeaklyModular (F : Finset V → ℝ) (γ η : ℝ) (k q : ℕ) : Prop :=
  0 < γ ∧ 0 < η ∧ SubmodRatio F γ k ∧ SupermodRatio F η q

/-- **`a`-weakly DR-submodular** (El Halabi and Jegelka, Def. 1). -/
def WeaklyDRSubmodular (F : Finset V → ℝ) (a : ℝ) : Prop :=
  ∀ S U j, S ⊆ U → j ∉ U → a * gain F U j ≤ gain F S j

/-- **`b`-weakly DR-supermodular** (El Halabi and Jegelka, Def. 1). -/
def WeaklyDRSupermodular (F : Finset V → ℝ) (b : ℝ) : Prop :=
  ∀ S U j, S ⊆ U → j ∉ U → b * gain F S j ≤ gain F U j

/-- **`(a, b)`-weakly DR-modular** (El Halabi and Jegelka, Def. 1), with `a, b > 0`. -/
def WeaklyDRModular (F : Finset V → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ WeaklyDRSubmodular F a ∧ WeaklyDRSupermodular F b

/-- Modular: the gain of every set is the sum of the gains of its items. -/
def Modular (F : Finset V → ℝ) : Prop :=
  ∀ S T, Disjoint S T → F (S ∪ T) - F S = ∑ j ∈ T, gain F S j

/-! ### Curvature is the DR condition -/

/-- The generalized curvature `α` (Definition 3) is `(1 - α)`-weak DR-supermodularity. -/
theorem generalized_curvature_iff (F : Finset V → ℝ) (α : ℝ) :
    (∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
      ↔ WeaklyDRSupermodular F (1 - α) := Iff.rfl

/-- The inverse generalized curvature `β` (Definition 4) is `(1 - β)`-weak DR-submodularity. -/
theorem inverse_curvature_iff (F : Finset V → ℝ) (β : ℝ) :
    (∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
      ↔ WeaklyDRSubmodular F (1 - β) := Iff.rfl

/-! ### The DR conditions imply the ratios -/

/-- `a`-weak DR-submodularity gives the submodularity ratio `a`, for sets of every size. -/
theorem submodRatio_of_DR (F : Finset V → ℝ) (a : ℝ) (h : WeaklyDRSubmodular F a)
    (k : ℕ) : SubmodRatio F a k := by
  intro S T hST _
  have hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - (1 - a)) * gain F U j ≤ gain F S j := by
    intro S U j h1 h2; rw [sub_sub_cancel]; exact h S U j h1 h2
  have := gamma_of_beta F (1 - a) hinv S T hST
  rwa [sub_sub_cancel] at this

/-- `b`-weak DR-supermodularity gives the supermodularity ratio `b`, for sets of every
size. -/
theorem supermodRatio_of_DR (F : Finset V → ℝ) (b : ℝ) (h : WeaklyDRSupermodular F b)
    (q : ℕ) : SupermodRatio F b q := by
  have key : ∀ (T S : Finset V), Disjoint S T →
      b * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro S _; simp
    | insert t T ht ih =>
      intro S hST
      have htS : t ∉ S := Finset.disjoint_right.mp hST (Finset.mem_insert_self _ _)
      have hST' : Disjoint S T :=
        Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hST
      have h1 := h S (S ∪ T) t Finset.subset_union_left (by simp [htS, ht])
      have h2 := ih S hST'
      rw [Finset.sum_insert ht, Finset.union_insert]
      unfold gain at h1 ⊢
      unfold gain at h2
      nlinarith
  intro S T hST _
  exact key T S hST

/-- **Weakly DR-modular implies weakly modular**, with `γ = a` and `η = b`. -/
theorem weaklyModular_of_DR (F : Finset V → ℝ) (a b : ℝ) (h : WeaklyDRModular F a b)
    (k q : ℕ) : WeaklyModular F a b k q :=
  ⟨h.1, h.2.1, submodRatio_of_DR F a h.2.2.1 k, supermodRatio_of_DR F b h.2.2.2 q⟩

/-- Proposition 1 of Bogunovic et al., which Section 2.2 cites: curvatures `α, β < 1` give a
weakly modular function with `γ = 1 - β` and `η = 1 - α`. -/
theorem weaklyModular_of_curvature (F : Finset V → ℝ) (α β : ℝ) (hα : α < 1) (hβ : β < 1)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j) (k q : ℕ) :
    WeaklyModular F (1 - β) (1 - α) k q :=
  weaklyModular_of_DR F (1 - β) (1 - α) ⟨by linarith, by linarith, hinv, hcurv⟩ k q

/-! ### Set form and per-item form agree for exact sub- and supermodularity -/

/-- One added item at a time extends a per-item inequality to every superset. -/
private lemma extend_sub (F : Finset V → ℝ)
    (hstep : ∀ B d j, d ∉ B → j ∉ B → d ≠ j → gain F (insert d B) j ≤ gain F B j) :
    WeaklyDRSubmodular F 1 := by
  intro S U j hSU hjU
  have hjS : j ∉ S := fun h => hjU (hSU h)
  have claim : ∀ D : Finset V, Disjoint D S → j ∉ D → gain F (S ∪ D) j ≤ gain F S j := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert d D hd ih =>
      intro hDS hjD
      have hdS : d ∉ S := Finset.disjoint_left.mp hDS (Finset.mem_insert_self _ _)
      have hDS' : Disjoint D S :=
        Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hDS
      have hjD' : j ∉ D := fun h => hjD (Finset.mem_insert_of_mem h)
      have hdj : d ≠ j := fun h => hjD (h ▸ Finset.mem_insert_self _ _)
      rw [Finset.union_insert]
      exact (hstep (S ∪ D) d j (by simp [hdS, hd]) (by simp [hjS, hjD']) hdj).trans
        (ih hDS' hjD')
  have := claim (U \ S) Finset.sdiff_disjoint (fun h => hjU (Finset.mem_sdiff.1 h).1)
  rw [Finset.union_sdiff_of_subset hSU] at this
  rw [one_mul]; exact this

private lemma extend_super (F : Finset V → ℝ)
    (hstep : ∀ B d j, d ∉ B → j ∉ B → d ≠ j → gain F B j ≤ gain F (insert d B) j) :
    WeaklyDRSupermodular F 1 := by
  intro S U j hSU hjU
  have hjS : j ∉ S := fun h => hjU (hSU h)
  have claim : ∀ D : Finset V, Disjoint D S → j ∉ D → gain F S j ≤ gain F (S ∪ D) j := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert d D hd ih =>
      intro hDS hjD
      have hdS : d ∉ S := Finset.disjoint_left.mp hDS (Finset.mem_insert_self _ _)
      have hDS' : Disjoint D S :=
        Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hDS
      have hjD' : j ∉ D := fun h => hjD (Finset.mem_insert_of_mem h)
      have hdj : d ≠ j := fun h => hjD (h ▸ Finset.mem_insert_self _ _)
      rw [Finset.union_insert]
      exact (ih hDS' hjD').trans
        (hstep (S ∪ D) d j (by simp [hdS, hd]) (by simp [hjS, hjD']) hdj)
  have := claim (U \ S) Finset.sdiff_disjoint (fun h => hjU (Finset.mem_sdiff.1 h).1)
  rw [Finset.union_sdiff_of_subset hSU] at this
  rw [one_mul]; exact this

/-- The pair inequality from a two-item set. -/
private lemma pair_identity (F : Finset V → ℝ) (B : Finset V) (d j : V) (hdj : d ≠ j) :
    F (B ∪ {d, j}) - F B - ∑ x ∈ ({d, j} : Finset V), gain F B x
      = gain F (insert d B) j - gain F B j := by
  rw [Finset.sum_pair hdj]
  have e : B ∪ {d, j} = insert j (insert d B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [e]; unfold gain; ring

private lemma pair_facts (B : Finset V) (d j : V) (hd : d ∉ B) (hj : j ∉ B) (hdj : d ≠ j) :
    Disjoint B {d, j} ∧ ({d, j} : Finset V).card = 2 := by
  refine ⟨?_, Finset.card_pair hdj⟩
  rw [Finset.disjoint_right]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- **Exact submodularity: set form = per-item form.** For `k ≥ 2`, the submodularity ratio
`1` is equivalent to `1`-weak DR-submodularity (diminishing returns). -/
theorem submod_set_iff_DR (F : Finset V → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    SubmodRatio F 1 k ↔ WeaklyDRSubmodular F 1 := by
  refine ⟨fun h => extend_sub F ?_, fun h => submodRatio_of_DR F 1 h k⟩
  intro B d j hd hj hdj
  obtain ⟨hdisj, hcard⟩ := pair_facts B d j hd hj hdj
  have h1 := h B {d, j} hdisj (by rw [hcard]; exact hk)
  have h2 := pair_identity F B d j hdj
  linarith

/-- **Exact supermodularity: set form = per-item form.** For `q ≥ 2`, the supermodularity
ratio `1` is equivalent to `1`-weak DR-supermodularity (increasing returns). -/
theorem supermod_set_iff_DR (F : Finset V → ℝ) (q : ℕ) (hq : 2 ≤ q) :
    SupermodRatio F 1 q ↔ WeaklyDRSupermodular F 1 := by
  refine ⟨fun h => extend_super F ?_, fun h => supermodRatio_of_DR F 1 h q⟩
  intro B d j hd hj hdj
  obtain ⟨hdisj, hcard⟩ := pair_facts B d j hd hj hdj
  have h1 := h B {d, j} hdisj (by rw [hcard]; exact hq)
  have h2 := pair_identity F B d j hdj
  linarith

/-- **Modular exactly when `α = β = 0`**: `F` is modular if and only if it is `1`-weakly
DR-submodular and `1`-weakly DR-supermodular. -/
theorem modular_iff (F : Finset V → ℝ) :
    Modular F ↔ WeaklyDRSubmodular F 1 ∧ WeaklyDRSupermodular F 1 := by
  constructor
  · intro h
    refine ⟨(submod_set_iff_DR F 2 le_rfl).1 ?_, (supermod_set_iff_DR F 2 le_rfl).1 ?_⟩
    · intro S T hST _; rw [h S T hST, one_mul]
    · intro S T hST _; rw [h S T hST, one_mul]
  · rintro ⟨h1, h2⟩ S T hST
    have a := submodRatio_of_DR F 1 h1 T.card S T hST le_rfl
    have b := supermodRatio_of_DR F 1 h2 T.card S T hST le_rfl
    rw [one_mul] at a b
    linarith

/-! ### Further facts stated in Section 2 -/

/-- Section 2: `F` is normalized and monotone. -/
def NormalizedMonotone (F : Finset V → ℝ) : Prop :=
  F ∅ = 0 ∧ ∀ S T, S ⊆ T → F S ≤ F T

/-- Definition 1: a ratio for sets of at most `k` items is also one for fewer items. -/
theorem SubmodRatio.mono {F : Finset V → ℝ} {γ : ℝ} {k k' : ℕ} (h : SubmodRatio F γ k)
    (hk : k' ≤ k) : SubmodRatio F γ k' :=
  fun S T hST hT => h S T hST (hT.trans hk)

/-- Definition 1: a constant valid for sets of every size (the ratio of Bian et al. and of
Bogunovic et al.) is valid for sets of at most `k` items, so that ratio is no larger than
`γ_{V,k}`. -/
theorem submodRatio_of_all {F : Finset V → ℝ} {γ : ℝ}
    (h : ∀ S T, Disjoint S T → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j) (k : ℕ) :
    SubmodRatio F γ k :=
  fun S T hST _ => h S T hST

/-- Definition 2: the global supermodularity ratio `η` is valid for batches of at most `q` items
and for `S = ∅`, so both restricted constants are at least `η`. -/
theorem supermod_global_restrict {F : Finset V → ℝ} {η : ℝ}
    (h : ∀ S T, Disjoint S T → η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S) (q : ℕ) :
    SupermodRatio F η q ∧ ∀ T : Finset V, η * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅ :=
  ⟨fun S T hST _ => h S T hST, fun T => h ∅ T (Finset.disjoint_empty_left T)⟩

/-- Section 2: every monotone function satisfies Definition 3 with `α = 1`. -/
theorem monotone_alpha_one {F : Finset V → ℝ} (hmono : ∀ S T, S ⊆ T → F S ≤ F T) :
    WeaklyDRSupermodular F (1 - 1) := by
  intro S U j _ _
  rw [sub_self, zero_mul]; exact gain_nonneg F hmono U j

/-- A function is modular exactly when `γ = η = 1` (for `k, q ≥ 2`). Section 2.2 states the
same for `α = β = 0`. -/
theorem modular_iff_ratios (F : Finset V → ℝ) (k q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q) :
    Modular F ↔ SubmodRatio F 1 k ∧ SupermodRatio F 1 q := by
  rw [modular_iff, submod_set_iff_DR F k hk, supermod_set_iff_DR F q hq]

/-! ### Theorem 1 in the language of the classes -/

/-- **Theorem 1 for weakly modular functions.** If `F` is weakly modular with ratios `γ`
(sets of at most `k = q l` items) and `η` (batches of at most `q`), and `(1-α)`-weakly
DR-supermodular, batch greedy secures `φ_l · F(O)`. -/
theorem theorem1_wm (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hwm : WeaklyModular F γ η (q * l) q) (hdr : WeaklyDRSupermodular F (1 - α))
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    phi α (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem1 F Q O q l γ η α hq hwm.1 hγ1 hwm.2.1.le hη1 hα0 hα1 hF0 hmono hwm.2.2.1
    hwm.2.2.2 hdr hQcard hQdisj hgreedy hO

end WeaklyModularCurvature
