import WeaklyModularCurvature.Classes
import WeaklyModularCurvature.Known
import WeaklyModularCurvature.Examples
import WeaklyModularCurvature.OneEta

/-!
# Sanity check: the hypotheses of every theorem can hold

A theorem with contradictory hypotheses would be vacuously true. This file applies every
theorem, lemma and known result of the paper to concrete instances and discharges all
hypotheses. The function is `F(S) = |S|` (so `γ = η = 1` and `α = β = 0`, or any
`α, β ∈ [0, 1]`). The runs are:

* greedy with one item per round, `{0}, {1}, {2}` on `ℕ`, which never picks an item of
  `O = {10, 11, 12}`, so the arguments of Sections 3 and 4 apply,
* a single round of three items, `{0, 1, 2}`,
* greedy with one item on the finite ground set `Bool`, for K2, whose total curvature needs a
  finite ground set.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature.Sanity

/-! ### The function `F(S) = |S|` on any ground set -/

section CardF

variable {V : Type*}

/-- The modular function `F(S) = |S|`. -/
def cardF (S : Finset V) : ℝ := S.card

lemma cardF_empty : cardF (∅ : Finset V) = 0 := by simp [cardF]

lemma cardF_mono : ∀ S T : Finset V, S ⊆ T → cardF S ≤ cardF T := fun S T h => by
  unfold cardF; exact_mod_cast Finset.card_le_card h

variable [DecidableEq V]

lemma gain_cardF (S : Finset V) (j : V) : gain cardF S j = if j ∈ S then 0 else 1 := by
  unfold gain cardF
  split_ifs with h
  · rw [Finset.insert_eq_of_mem h]; ring
  · rw [Finset.card_insert_of_notMem h]; push_cast; ring

lemma gain_cardF_le (S : Finset V) (j : V) : gain cardF S j ≤ 1 := by
  rw [gain_cardF]; split_ifs <;> norm_num

lemma gain_cardF_new (S : Finset V) (j : V) (h : j ∉ S) : gain cardF S j = 1 := by
  rw [gain_cardF, ite_eq_right h]

lemma sum_gain_cardF (S T : Finset V) (h : Disjoint S T) :
    ∑ j ∈ T, gain cardF S j = cardF (S ∪ T) - cardF S := by
  have h1 : ∀ j ∈ T, gain cardF S j = 1 := fun j hj =>
    gain_cardF_new S j (Finset.disjoint_right.1 h hj)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold cardF
  rw [Finset.card_union_of_disjoint h]; push_cast; ring

lemma cardF_ratio (S T : Finset V) (h : Disjoint S T) :
    1 * (cardF (S ∪ T) - cardF S) ≤ ∑ j ∈ T, gain cardF S j := by
  rw [sum_gain_cardF S T h]; linarith

lemma cardF_ratio' (S T : Finset V) (h : Disjoint S T) :
    1 * ∑ j ∈ T, gain cardF S j ≤ cardF (S ∪ T) - cardF S := by
  rw [sum_gain_cardF S T h]; linarith

lemma cardF_superadd : ∀ T : Finset V,
    1 * ∑ j ∈ T, gain (cardF (V := V)) ∅ j ≤ cardF (∅ ∪ T) - cardF (∅ : Finset V) :=
  fun T => cardF_ratio' ∅ T (Finset.disjoint_empty_left T)

lemma cardF_curv (c : ℝ) (hc : 0 ≤ c) :
    ∀ (S U : Finset V) (j : V), S ⊆ U → j ∉ U → (1 - c) * gain cardF S j ≤ gain cardF U j := by
  intro S U j hSU hjU
  rw [gain_cardF_new S j (fun h => hjU (hSU h)), gain_cardF_new U j hjU]; linarith

lemma cardF_inv (c : ℝ) (hc : 0 ≤ c) :
    ∀ (S U : Finset V) (j : V), S ⊆ U → j ∉ U → (1 - c) * gain cardF U j ≤ gain cardF S j := by
  intro S U j hSU hjU
  rw [gain_cardF_new S j (fun h => hjU (hSU h)), gain_cardF_new U j hjU]; linarith

lemma cardF_sub : ∀ (S U : Finset V) (j : V), S ⊆ U → j ∉ U →
    gain cardF U j ≤ gain cardF S j := by
  intro S U j hSU hjU
  rw [gain_cardF_new S j (fun h => hjU (hSU h)), gain_cardF_new U j hjU]

lemma cardF_tot [Fintype V] :
    ∀ j : V, (1 - 0) * gain cardF ∅ j ≤ gain cardF (Finset.univ.erase j) j := by
  intro j
  rw [gain_cardF_new _ j (by simp), gain_cardF_new _ j (Finset.notMem_erase j _)]; norm_num

end CardF

/-! ### Cardinality runs -/

/-- Greedy with one item per round: `{0}, {1}, {2}, …`. -/
def Qs : ℕ → Finset ℕ := fun i => {i}

/-- The comparison set, three items that greedy never picks. -/
def Os : Finset ℕ := {10, 11, 12}

lemma runA_Qs (i : ℕ) : runA Qs i = range i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [runA_succ, ih, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]; rfl

lemma Qs_card (l : ℕ) : ∀ i < l, (Qs i).card = 1 := fun i _ => Finset.card_singleton i

lemma Qs_disj (l : ℕ) : ∀ i < l, Disjoint (Qs i) (runA Qs i) := by
  intro i _; rw [runA_Qs]; simp [Qs]

lemma Qs_greedy (l : ℕ) : ∀ i < l, ∀ a ∈ Qs i, ∀ b, b ∉ runA Qs i → b ∉ Qs i →
    gain cardF (runA Qs i) b ≤ gain cardF (runA Qs i) a := by
  intro i _ a ha b _ _
  simp only [Qs, Finset.mem_singleton] at ha
  subst ha
  rw [runA_Qs, gain_cardF_new (range a) a (by simp)]
  exact gain_cardF_le _ _

lemma Os_card : Os.card = 1 * 3 := by decide

/-- The greedy run never picks an item of `Os`, so the argument of Section 4 applies. -/
lemma Qs_avoid : ∀ i < 3, Disjoint (Qs i) Os := by
  intro i hi
  change Disjoint ({i} : Finset ℕ) Os
  rw [Finset.disjoint_singleton_left]
  simp [Os]
  omega

/-- A single round of three items: `{0, 1, 2}`. -/
def Q1 : ℕ → Finset ℕ := fun _ => range 3

lemma Q1_card : ∀ i < 1, (Q1 i).card = 3 := fun _ _ => Finset.card_range 3

lemma Q1_disj : ∀ i < 1, Disjoint (Q1 i) (runA Q1 i) := by
  intro i hi; obtain rfl : i = 0 := by omega
  simp [runA]

lemma Q1_greedy : ∀ i < 1, ∀ a ∈ Q1 i, ∀ b, b ∉ runA Q1 i → b ∉ Q1 i →
    gain cardF (runA Q1 i) b ≤ gain cardF (runA Q1 i) a := by
  intro i hi a _ b _ _; obtain rfl : i = 0 := by omega
  rw [show runA Q1 0 = ∅ from rfl, gain_cardF_new ∅ a (by simp)]
  exact gain_cardF_le _ _

lemma Os_card' : Os.card = 3 * 1 := by decide


/-! ### A run on the finite ground set `Bool` -/

/-- Greedy with one item on `Bool`: it picks `false`. -/
def QB : ℕ → Finset Bool := fun _ => {false}

/-- The comparison set `{true}`. -/
def OB : Finset Bool := {true}

lemma QB_card : ∀ i < 1, (QB i).card = 1 := fun _ _ => Finset.card_singleton false

lemma QB_disj : ∀ i < 1, Disjoint (QB i) (runA QB i) := by
  intro i hi; obtain rfl : i = 0 := by omega
  simp [runA]

lemma QB_greedy : ∀ i < 1, ∀ a ∈ QB i, ∀ b, b ∉ runA QB i → b ∉ QB i →
    gain cardF (runA QB i) b ≤ gain cardF (runA QB i) a := by
  intro i hi a ha b _ _; obtain rfl : i = 0 := by omega
  simp only [QB, Finset.mem_singleton] at ha
  subst ha
  rw [show runA QB 0 = ∅ from rfl, gain_cardF_new ∅ false (by simp)]
  exact gain_cardF_le _ _

lemma OB_card : OB.card = 1 * 1 := by decide

/-! ### Section 2 -/

example := chain_rule (cardF (V := ℕ)) {0} {1} {2}

example := telescoping (cardF (V := ℕ)) {0} id 3

/-! ### Lemmas 1 to 5 -/

example := gap_recursion_gap (fun _ => (0 : ℝ)) (fun _ => 0) 1 1 2 zero_le_one (by norm_num)
  (fun _ _ => by simp) (fun _ _ => by simp)

example := curvature_step (cardF (V := ℕ)) 0 cardF_empty (cardF_curv 0 le_rfl) {0} Os
  (by decide)

example := averaging_step cardF Qs Os 1 3 cardF_mono (Qs_card 3) (Qs_disj 3) (Qs_greedy 3)
  Os_card one_pos 0 (by norm_num)

example := batch_step cardF Qs Os 1 3 1 1 one_pos zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h) (Qs_card 3)
  (Qs_disj 3) (Qs_greedy 3) Os_card one_pos 0 (by norm_num)

example := superadd_step (cardF (V := ℕ)) 3 1 1 0 zero_le_one cardF_empty
  (fun S T h _ => cardF_ratio S T h) cardF_superadd (cardF_inv 0 le_rfl) {0} Os (by decide)
  (by decide)

example := total_curvature_dr (cardF (V := Bool)) 0 zero_le_one cardF_sub cardF_tot

/-! ### The known results K1 to K6 -/

example := known_nwf cardF Qs Os 3 (by norm_num) cardF_empty cardF_mono cardF_sub (Qs_card 3)
  (Qs_disj 3) (Qs_greedy 3) Os_card

example := known_cc cardF QB OB 1 0 one_pos le_rfl zero_le_one cardF_empty cardF_mono cardF_sub
  cardF_tot QB_card QB_disj QB_greedy OB_card

example := known_dk cardF Qs Os 3 1 (by norm_num) one_pos le_rfl cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := known_bian cardF Qs Os 3 1 0 (by norm_num) one_pos le_rfl le_rfl zero_le_one
  cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h) (cardF_curv 0 le_rfl) (Qs_card 3)
  (Qs_disj 3) (Qs_greedy 3) Os_card

example := known_bogunovic cardF Qs Os 3 0 (by norm_num) le_rfl zero_lt_one cardF_empty
  cardF_mono (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := known_sakaue cardF Qs Os 1 3 1 1 one_pos (by norm_num) one_pos le_rfl zero_le_one
  le_rfl cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h)
  (fun S T h _ => cardF_ratio' S T h) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := known_sakaue_submodular cardF Qs Os 1 3 1 one_pos (by norm_num) zero_le_one le_rfl
  cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h)
  (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := recover_bian cardF Qs Os 3 1 0 one_pos le_rfl le_rfl zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (cardF_curv 0 le_rfl) (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

example := recover_jmm cardF Qs Os 1 3 1 1 one_pos one_pos le_rfl zero_le_one le_rfl
  cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h)
  (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

/-! ### Theorems 1 and 2 and Corollary 3 -/

example := theorem1 cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl le_rfl
  zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h)
  (fun S T h _ => cardF_ratio' S T h) (cardF_curv 0 le_rfl) (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

example := theorem1_exp cardF Qs Os 1 3 1 1 (1 / 2) one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl (by norm_num) (by norm_num) cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h)
  (cardF_curv (1 / 2) (by norm_num)) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem1_Phi cardF Qs Os 1 3 1 1 0 one_pos (by norm_num) one_pos le_rfl zero_le_one
  le_rfl le_rfl zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h)
  (fun S T h _ => cardF_ratio' S T h) (cardF_curv 0 le_rfl) (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

example := theorem1_no_overlap cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  le_rfl zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h)
  (fun S T h _ => cardF_ratio' S T h) (cardF_curv 0 le_rfl) (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card Qs_avoid

example := theorem2 cardF Qs Os 1 3 1 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h)
  (fun S T h _ => cardF_ratio' S T h) cardF_superadd (cardF_inv 0 le_rfl) (Qs_card 3)
  (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_Phi cardF Qs Os 1 3 1 1 1 0 one_pos (by norm_num) one_pos le_rfl zero_le_one
  le_rfl zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h) cardF_superadd
  (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_no_overlap cardF Qs Os 1 3 1 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h) cardF_superadd
  (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card Qs_avoid

example := four_parameter cardF Qs Os 1 3 1 1 1 0 0 one_pos one_pos le_rfl zero_le_one le_rfl
  zero_le_one le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h) cardF_superadd
  (cardF_curv 0 le_rfl) (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := four_parameter_exp cardF Qs Os 1 3 1 1 1 0 0 one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty
  cardF_mono (fun S T h _ => cardF_ratio S T h) (fun S T h _ => cardF_ratio' S T h)
  cardF_superadd (cardF_curv 0 le_rfl) (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

/-! ### The same results with the parameter inequalities along the run (Definition 5) -/

lemma Qs_runSub : RunSubmodRatio cardF Qs (1 * 3) 3 1 :=
  runSubmodRatio_of cardF Qs _ 3 1 (fun S T h _ => cardF_ratio S T h)

lemma Qs_runSup : RunSupermodRatio cardF Qs 3 1 :=
  runSupermodRatio_of cardF Qs 1 3 1 (fun S T h _ => cardF_ratio' S T h) (Qs_card 3) (Qs_disj 3)

lemma Qs_runCurv : RunCurvature cardF Qs (1 * 3) 3 0 :=
  runCurvature_of cardF Qs _ 3 0 (cardF_curv 0 le_rfl)

lemma Qs_runInv : RunInvCurvature cardF Qs 3 0 :=
  runInvCurvature_of cardF Qs 3 0 (cardF_inv 0 le_rfl)

lemma Qs_runSuperadd : RunSuperadd cardF Qs (1 * 3) 3 1 :=
  runSuperadd_of cardF Qs _ 3 1 cardF_superadd

example := batch_step_run cardF Qs Os 1 3 1 1 one_pos zero_le_one cardF_empty cardF_mono
  Qs_runSub Qs_runSup (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card one_pos 0 (by norm_num)

example := theorem1_run cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl le_rfl
  zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup Qs_runCurv (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

example := theorem1_run_Phi cardF Qs Os 1 3 1 1 0 one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup Qs_runCurv
  (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem1_no_overlap_run cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one
  le_rfl le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup Qs_runCurv (Qs_card 3)
  (Qs_disj 3) (Qs_greedy 3) Os_card Qs_avoid

example := theorem2_run cardF Qs Os 1 3 1 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup
  Qs_runSuperadd Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_run_Phi cardF Qs Os 1 3 1 1 1 0 one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub
  Qs_runSup Qs_runSuperadd Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_no_overlap_run cardF Qs Os 1 3 1 1 1 0 one_pos one_pos le_rfl zero_le_one
  le_rfl zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup
  Qs_runSuperadd Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card Qs_avoid

example := four_parameter_run cardF Qs Os 1 3 1 1 1 0 0 one_pos one_pos le_rfl zero_le_one
  le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty cardF_mono
  Qs_runSub Qs_runSup Qs_runSuperadd Qs_runCurv Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3)
  Os_card

example := four_parameter_run_exp cardF Qs Os 1 3 1 1 1 0 0 one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty
  cardF_mono Qs_runSub Qs_runSup Qs_runSuperadd Qs_runCurv Qs_runInv (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

/-! ### The same results with one supermodularity ratio `η` (`OneEta.lean`) -/

lemma cardF_all : SupermodRatioAll (cardF (V := ℕ)) 1 := fun S T h => cardF_ratio' S T h

example := theorem1_one_eta cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  le_rfl zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h) cardF_all
  (cardF_curv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem1_one_eta_exp cardF Qs Os 1 3 1 1 (1 / 2) one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl (by norm_num) (by norm_num) cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) cardF_all (cardF_curv (1 / 2) (by norm_num)) (Qs_card 3)
  (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_one_eta_run cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup Qs_runSuperadd Qs_runInv
  (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_one_eta_run_Phi cardF Qs Os 1 3 1 1 0 one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup
  Qs_runSuperadd Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_one_eta cardF Qs Os 1 3 1 1 0 one_pos one_pos le_rfl zero_le_one le_rfl
  le_rfl zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h) cardF_all
  (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := theorem2_one_eta_Phi cardF Qs Os 1 3 1 1 0 one_pos (by norm_num) one_pos le_rfl
  zero_le_one le_rfl le_rfl zero_le_one cardF_empty cardF_mono (fun S T h _ => cardF_ratio S T h)
  cardF_all (cardF_inv 0 le_rfl) (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := four_parameter_one_eta_run cardF Qs Os 1 3 1 1 0 0 one_pos one_pos le_rfl zero_le_one
  le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty cardF_mono Qs_runSub Qs_runSup
  Qs_runSuperadd Qs_runCurv Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := four_parameter_one_eta_run_exp cardF Qs Os 1 3 1 1 0 0 one_pos (by norm_num) one_pos
  le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty cardF_mono
  Qs_runSub Qs_runSup Qs_runSuperadd Qs_runCurv Qs_runInv (Qs_card 3) (Qs_disj 3) (Qs_greedy 3)
  Os_card

example := four_parameter_one_eta cardF Qs Os 1 3 1 1 0 0 one_pos one_pos le_rfl zero_le_one
  le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) cardF_all (cardF_curv 0 le_rfl) (cardF_inv 0 le_rfl)
  (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

example := four_parameter_one_eta_exp cardF Qs Os 1 3 1 1 0 0 one_pos (by norm_num) one_pos
  le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl zero_le_one cardF_empty cardF_mono
  (fun S T h _ => cardF_ratio S T h) cardF_all (cardF_curv 0 le_rfl) (cardF_inv 0 le_rfl)
  (Qs_card 3) (Qs_disj 3) (Qs_greedy 3) Os_card

/-! ### The three-item function and the classes -/

example := trap_greedy 1 one_pos

example := trap_batch 1 one_pos

example := trap_parameters 1

example := weaklyModular_of_curvature (cardF (V := ℕ)) 0 0 one_pos one_pos
  (cardF_curv 0 le_rfl) (cardF_inv 0 le_rfl) 3 1

example := theorem1_wm cardF Qs Os 1 3 1 1 0 one_pos le_rfl le_rfl le_rfl zero_le_one
  cardF_empty cardF_mono ⟨one_pos, one_pos, fun S T h _ => cardF_ratio S T h,
    fun S T h _ => cardF_ratio' S T h⟩ (cardF_curv 0 le_rfl) (Qs_card 3) (Qs_disj 3)
  (Qs_greedy 3) Os_card

end WeaklyModularCurvature.Sanity
