import WeaklyModularCurvature.Classes

/-!
# The functions `F_1` and `F_2` of Section 2.2

The ground set is `{a, b}` with `a = false` and `b = true`. The redundant pair `F_2`
has `F({a}) = F({b}) = F({a, b}) = 1`. The complementary pair `F_1` has
`F({a}) = F({b}) = ε` and `F({a, b}) = 1` for `0 < ε ≤ 1/2`. Every value that the paper states
is the best constant: the ratios are the largest values that satisfy Definitions 1 and 2 and its
restriction to `S = ∅`, and the curvatures are the smallest values that satisfy Definitions 3
and 4. The three-item function is in
`Known.lean`.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature.Examples

/-- The four subsets of `{a, b}`. -/
lemma bool_subsets (S : Finset Bool) :
    S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by
  revert S; decide

/-- Two items that report the same event. -/
def redF (S : Finset Bool) : ℝ := if S = ∅ then 0 else 1

/-- Two items that are useful only together. -/
def compF (ε : ℝ) (S : Finset Bool) : ℝ :=
  if S.card = 0 then 0 else if S.card = 1 then ε else 1

/-! ### The redundant pair: `γ = 1`, `η = 1/2`, `α = 1`, `β = 0` -/

lemma red_submod : SubmodRatio redF 1 2 := by
  intro S T hST _
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets T with rfl | rfl | rfl | rfl <;>
  simp [redF, gain] at hST ⊢

lemma red_supermod : SupermodRatio redF (1 / 2) 2 := by
  intro S T hST _
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets T with rfl | rfl | rfl | rfl <;>
  simp [redF, gain] at hST ⊢ <;> norm_num

lemma red_drsub : WeaklyDRSubmodular redF (1 - 0) := by
  intro S U j hSU hjU
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets U with rfl | rfl | rfl | rfl <;>
  cases j <;> simp [redF, gain] at hSU hjU ⊢

lemma red_mono : ∀ S T : Finset Bool, S ⊆ T → redF S ≤ redF T := by
  intro S T hST
  unfold redF
  split_ifs with h1 h2 h2 <;> norm_num
  exact absurd (Finset.subset_empty.1 (h2 ▸ hST)) h1

/-- **Section 2, the redundant pair.** `γ = 1` and `η = 1/2` are the largest ratios, and
`α = 1` and `β = 0` are the smallest curvatures. -/
theorem redundant_pair :
    IsGreatest {g : ℝ | SubmodRatio redF g 2} 1 ∧
    IsGreatest {e : ℝ | SupermodRatio redF e 2} (1 / 2) ∧
    IsLeast {a : ℝ | WeaklyDRSupermodular redF (1 - a)} 1 ∧
    IsLeast {b : ℝ | WeaklyDRSubmodular redF (1 - b)} 0 := by
  refine ⟨⟨red_submod, fun g hg => ?_⟩, ⟨red_supermod, fun e he => ?_⟩,
    ⟨monotone_alpha_one red_mono, fun a ha => ?_⟩, ⟨red_drsub, fun b hb => ?_⟩⟩
  · have h := hg ∅ {false} (Finset.disjoint_empty_left _) (by simp)
    simp [redF, gain] at h; linarith
  · have h := he ∅ {false, true} (Finset.disjoint_empty_left _) (by simp)
    simp [redF, gain] at h; linarith
  · have h := ha ∅ {false} true (Finset.empty_subset _) (by simp)
    simp [redF, gain] at h; linarith
  · have h := hb ∅ ∅ false le_rfl (by simp)
    simp [redF, gain] at h; linarith

/-- **`F_2`, total curvature.** For the redundant pair the least `c` with
`(1-c) ρ_j(∅) ≤ ρ_j(V \ {j})` for both items is `1`, the total curvature of Conforti and
Cornuéjols. -/
theorem redundant_total_curvature :
    IsLeast {c : ℝ | ∀ j : Bool, (1 - c) * gain redF ∅ j ≤ gain redF (Finset.univ.erase j) j}
      1 := by
  have e0 : (Finset.univ : Finset Bool).erase false = {true} := by decide
  have e1 : (Finset.univ : Finset Bool).erase true = {false} := by decide
  refine ⟨fun j => ?_, fun c hc => ?_⟩
  · cases j
    · rw [e0]; simp [redF, gain]
    · rw [e1]; simp [redF, gain]
  · have h := hc false
    rw [e0] at h
    simp [redF, gain] at h
    linarith

/-! ### The complementary pair: `γ = 2ε`, `η = 1`, `α = 0`, `β = (1-2ε)/(1-ε)` -/

lemma comp_submod (ε g : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hg : g ≤ 2 * ε) :
    SubmodRatio (compF ε) g 2 := by
  intro S T hST _
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets T with rfl | rfl | rfl | rfl <;>
  simp [compF, gain] at hST ⊢ <;> nlinarith

lemma comp_supermod (ε : ℝ) (hε2 : ε ≤ 1 / 2) : SupermodRatio (compF ε) 1 2 := by
  intro S T hST _
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets T with rfl | rfl | rfl | rfl <;>
  simp [compF, gain] at hST ⊢
  linarith

lemma comp_drsup (ε : ℝ) (hε2 : ε ≤ 1 / 2) :
    WeaklyDRSupermodular (compF ε) (1 - 0) := by
  intro S U j hSU hjU
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets U with rfl | rfl | rfl | rfl <;>
  cases j <;> simp [compF, gain] at hSU hjU ⊢ <;> linarith

-- One case of the 32 has an impossible subset hypothesis, which `decide` refutes after
-- `simp` has simplified it. The style linter flags that pattern, so it is switched off here.
set_option linter.flexible false in
lemma comp_drsub (ε x : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hx1 : x ≤ 1)
    (hx : x * (1 - ε) ≤ ε) : WeaklyDRSubmodular (compF ε) x := by
  intro S U j hSU hjU
  rcases bool_subsets S with rfl | rfl | rfl | rfl <;>
  rcases bool_subsets U with rfl | rfl | rfl | rfl <;>
  cases j <;> simp [compF, gain] at hSU hjU ⊢ <;> first | nlinarith | exact absurd hSU (by decide)

/-- **Section 2, the complementary pair.** For `0 < ε ≤ 1/2`, `γ = 2ε` and `η = 1` are the
largest ratios, and `α = 0` and `β = (1-2ε)/(1-ε)` are the smallest curvatures. -/
theorem complementary_pair (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    IsGreatest {g : ℝ | SubmodRatio (compF ε) g 2} (2 * ε) ∧
    IsGreatest {e : ℝ | SupermodRatio (compF ε) e 2} 1 ∧
    IsLeast {a : ℝ | WeaklyDRSupermodular (compF ε) (1 - a)} 0 ∧
    IsLeast {b : ℝ | WeaklyDRSubmodular (compF ε) (1 - b)} ((1 - 2 * ε) / (1 - ε)) := by
  have h1e : 0 < 1 - ε := by linarith
  have hx : 1 - (1 - 2 * ε) / (1 - ε) = ε / (1 - ε) := by field_simp; ring
  refine ⟨⟨comp_submod ε (2 * ε) hε hε2 le_rfl, fun g hg => ?_⟩,
    ⟨comp_supermod ε hε2, fun e he => ?_⟩, ⟨comp_drsup ε hε2, fun a ha => ?_⟩,
    ⟨?_, fun b hb => ?_⟩⟩
  · have h := hg ∅ {false, true} (Finset.disjoint_empty_left _) (by simp)
    simp [compF, gain] at h; linarith
  · have h := he ∅ {false} (Finset.disjoint_empty_left _) (by simp)
    simp [compF, gain] at h; nlinarith
  · have h := ha ∅ ∅ false le_rfl (by simp)
    simp [compF, gain] at h; nlinarith
  · change WeaklyDRSubmodular (compF ε) (1 - (1 - 2 * ε) / (1 - ε))
    rw [hx]
    apply comp_drsub ε _ hε hε2
    · rw [div_le_one h1e]; linarith
    · rw [div_mul_cancel₀ _ h1e.ne']
  · have h := hb ∅ {false} true (Finset.empty_subset _) (by simp)
    simp [compF, gain] at h
    rw [div_le_iff₀ h1e]
    nlinarith

/-! ### The two supermodularity ratios of Definition 2 are different

The ratio `η_q` asks for the inequality of Definition 2 at every base set but only for sets of
at most `q` items. The superadditivity ratio `η_∅` asks for it only at the empty base but for
sets of every size. Neither bounds the other. Every `F` has `η_1 = 1` (the remark after
Definition 2, `eta_one_of_q1`), while the redundant pair has `η_∅ = 1/2`. The function `sepF`
on three items has `η_∅ = 1` but `η_2 ≤ 1/2`. -/

/-- **Section 2.2, the redundant pair at the empty base.** `η_∅ = 1/2` is the largest constant
with `η_∅ Σ_{j ∈ T} F({j}) ≤ F(T)` for every `T`. -/
theorem redundant_superadd :
    IsGreatest {e : ℝ | ∀ T : Finset Bool, e * ∑ j ∈ T, gain redF ∅ j ≤ redF (∅ ∪ T) - redF ∅}
      (1 / 2) := by
  refine ⟨fun T => ?_, fun e he => ?_⟩
  · rcases bool_subsets T with rfl | rfl | rfl | rfl <;> simp [redF, gain] <;> norm_num
  · have h := he {false, true}
    simp [redF, gain] at h
    linarith

/-- The eight subsets of `{a, b, c}`, with `a = 0`, `b = 1` and `c = 2`. -/
lemma fin3_subsets (S : Finset (Fin 3)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨
      S = {0, 1, 2} := by
  revert S; decide

/-- `F(S) = [c ∈ S] (1 + [S ∩ {a, b} ≠ ∅])`: the item `c` is worth `1` alone and `2` with
`a` or `b`, and `a` and `b` are worth nothing without `c`. -/
def sepF (S : Finset (Fin 3)) : ℝ :=
  if (2 : Fin 3) ∈ S then (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 2 else 1) else 0

lemma sep_mono : ∀ S T : Finset (Fin 3), S ⊆ T → sepF S ≤ sepF T := by
  intro S T hST
  rcases fin3_subsets S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin3_subsets T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (simp [sepF]; done) | exact absurd hST (by decide)

/-- **Section 2.2, `η_∅ = 1` for `sepF`.** `F(T) ≥ Σ_{j ∈ T} F({j})` for every `T`, and no
larger constant works. -/
theorem sep_superadd :
    IsGreatest {e : ℝ | ∀ T : Finset (Fin 3),
      e * ∑ j ∈ T, gain sepF ∅ j ≤ sepF (∅ ∪ T) - sepF ∅} 1 := by
  refine ⟨fun T => ?_, fun e he => ?_⟩
  · rcases fin3_subsets T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sepF, gain]
  · have h := he {2}
    simp [sepF, gain] at h
    linarith

/-- **Section 2.2, `η_2 ≤ 1/2` for `sepF`.** At the base `{c}` the items `a` and `b` gain `1`
each alone and `1` together. -/
theorem sep_batch (e : ℝ) (he : SupermodRatio sepF e 2) : e ≤ 1 / 2 := by
  have h := he {2} {0, 1} (by decide) (by decide)
  simp [sepF, gain] at h
  linarith

end WeaklyModularCurvature.Examples
