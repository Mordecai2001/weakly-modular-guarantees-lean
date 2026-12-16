import WeaklyModularCurvature.Classes
import WeaklyModularCurvature.Credit

/-! # Adaptive value queries for the four global parameters -/
noncomputable section
open Finset MeasureTheory
namespace WeaklyModularCurvature.Oracle
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Val (V : Type) := Finset V → ℝ
def base (S : Finset V) : ℝ := S.card
def bump (H : Finset V) (r : ℝ) (S : Finset V) : ℝ :=
  base S + if S = H then r else 0

omit [Fintype V] [DecidableEq V] in
theorem base_ok : NormalizedMonotone (base (V := V)) := by
  refine ⟨by simp [base], fun S T h => ?_⟩
  unfold base
  exact_mod_cast card_le_card h

omit [Fintype V] in
theorem bump_ok {H : Finset V} (h : H.Nonempty) {r : ℝ} (a : -1 ≤ r) (b : r ≤ 1) :
    NormalizedMonotone (bump H r) := by
  refine ⟨by simp [bump,base,Ne.symm h.ne_empty], fun S T hST => ?_⟩
  by_cases e : S = T
  · subst T; exact le_rfl
  have d : (S.card : ℝ) + 1 ≤ T.card := by
    exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST,e⟩)
  unfold bump base
  split_ifs <;> linarith

omit [Fintype V] in
lemma base_gain {S : Finset V} {j : V} (hj : j ∉ S) : gain base S j = 1 := by
  simp [gain, base, card_insert_of_notMem hj]

omit [Fintype V] in
lemma spike_gain {H S : Finset V} {j : V} (hj : j ∉ S) (r : ℝ) :
    gain (bump H r) S j = 1 + (if insert j S = H then r else 0) -
      (if S = H then r else 0) := by
  unfold gain bump
  have h := base_gain hj
  unfold gain at h
  linarith

inductive Param | gamma | eta | alpha | beta

/-- For curvature we optimize the retained fraction, then subtract it from one. -/
def valid (p : Param) (F : Val V) (x : ℝ) : Prop :=
  match p with
  | .gamma => SubmodRatio F x (Fintype.card V)
  | .eta => SupermodRatio F x (Fintype.card V)
  | .alpha => WeaklyDRSupermodular F x
  | .beta => WeaklyDRSubmodular F x

def score (p : Param) (F : Val V) : ℝ :=
  sSup (insert 0 {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ valid p F x})

def target (p : Param) (F : Val V) : ℝ :=
  match p with
  | .gamma | .eta => score p F
  | .alpha | .beta => 1 - score p F

theorem base_score (p : Param) : score p (base (V := V)) = 1 := by
  have d : WeaklyDRSubmodular (base (V := V)) 1 ∧ WeaklyDRSupermodular (base (V := V)) 1 := by
    constructor <;> intro S T i h hi <;>
      simp [base_gain hi,base_gain (show i ∉ S from fun m => hi (h m))]
  have v : valid p (base (V := V)) 1 := by
    cases p
    · exact submodRatio_of_DR _ _ d.1 _
    · exact supermodRatio_of_DR _ _ d.2 _
    · exact d.2
    · exact d.1
  apply IsGreatest.csSup_eq
  refine ⟨Set.mem_insert_of_mem _ ⟨zero_le_one, le_rfl, v⟩, ?_⟩
  rintro x (rfl|hx)
  · exact zero_le_one
  · exact hx.2.1
variable {H : Finset V}

theorem hidden_bounds (hn : 4 ≤ Fintype.card V) (hh : H.card = Fintype.card V / 2)
    (p : Param) {z : ℝ} (hz : valid p (bump H (1/2)) z) :
    z ≤ (match p with | .gamma => 2/3 | .eta => 4/5 | _ => 1/2 : ℝ) := by
  have hc : 2 ≤ H.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  have hd : 1 < (univ \ H).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hd
  have u := (mem_sdiff.mp hi).2
  have v := (mem_sdiff.mp hj).2
  have nin : insert i H ≠ H := fun h => u (h ▸ mem_insert_self i H)
  have njn : insert j H ≠ H := fun h => v (h ▸ mem_insert_self j H)
  have ii : insert i (insert j H) ≠ H := fun h => u (h ▸ mem_insert_self i _)
  have ij : i ∉ insert j H := by simp [ne,u]
  have g : gain (bump H (1/2)) H i = 1/2 := by
    rw [spike_gain u]; norm_num [nin]
  have h0 : gain (bump H (1/2)) ∅ i = 1 := by
    rw [spike_gain (notMem_empty i)]
    have e : ({i} : Finset V) ≠ H := by intro h; rw [← h,card_singleton] at hc; omega
    simp [e,Ne.symm (show H.Nonempty from ⟨a,ha⟩).ne_empty]
  have h1 : gain (bump H (1/2)) (insert j H) i = 1 := by
    rw [spike_gain ij]; simp [ii,njn]
  cases p with
  | alpha =>
    have t := hz ∅ H i (empty_subset _) u
    rw [g,h0] at t
    norm_num; linarith
  | beta =>
    have t := hz H (insert j H) i (subset_insert _ _) ij
    rw [g,h1] at t
    norm_num; linarith
  | gamma =>
    have t := hz H {i,j} (by simp [disjoint_insert_right,u,v]) (card_le_univ _)
    have e : H ∪ {i,j} = insert i (insert j H) := by ext; simp
    rw [sum_insert (by simp [ne]),sum_singleton,g,spike_gain v,e] at t
    norm_num [bump,base,ii,njn,card_insert_of_notMem ij,card_insert_of_notMem v] at t
    norm_num; linarith
  | eta =>
    have w : i ∉ H.erase a := fun h => u (mem_of_mem_erase h)
    have ai : a ≠ i := by rintro rfl; contradiction
    have eu : insert i (H.erase a) ≠ H := fun h => u (h ▸ mem_insert_self i _)
    have ee : H.erase a ≠ H := fun h => notMem_erase a H (h.symm ▸ ha)
    have t := hz (H.erase a) {a,i} (by simp [disjoint_insert_right,w]) (card_le_univ _)
    have e : H.erase a ∪ {a,i} = insert i H := by
      ext x; simp; grind
    rw [sum_insert (by simp [ai]),sum_singleton,spike_gain (notMem_erase _ _),spike_gain w,e] at t
    have dc : ((H.erase a).card : ℝ) + 1 = H.card := by
      exact_mod_cast card_erase_add_one ha
    norm_num [bump,base,insert_erase ha,eu,ee,nin,card_insert_of_notMem u] at t
    norm_num; linarith

theorem separated (hn : 4 ≤ Fintype.card V) (hh : H.card = Fintype.card V / 2)
    (p : Param) (x : ℝ) (h : |x - target p (base (V := V))| < 1/10)
    (e : |x - target p (bump H (1/2))| < 1/10) : False := by
  have b : score p (bump H (1/2)) ≤ 4/5 := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro z (rfl|hz)
    · norm_num
    · have t := hidden_bounds hn hh p hz.2.2
      cases p <;> norm_num at t <;> linarith
  cases p <;> simp only [target,base_score,abs_lt] at h e <;> linarith

/-- A fixed random tape determines a transcript. An adaptive value algorithm cannot
change its answer if all the oracle replies in this transcript stay the same. -/
structure Algorithm (V Ω : Type) where
  queries : Ω → Val V → Finset (Finset V)
  out : Ω → Val V → ℝ
  stable : ∀ w F G, (∀ T ∈ queries w F, F T = G T) → out w F = out w G

variable {Ω : Type} (A : Algorithm V Ω) (p : Param)

def success (F : Val V) (w : Ω) : ℝ := by
  classical
  exact if |A.out w F - target p F| < 1/10 then 1 else 0

lemma hit (hn : 4 ≤ Fintype.card V) (hh : H.card = Fintype.card V / 2) (w : Ω)
    (a : |A.out w base - target p (base (V := V))| < 1/10)
    (b : |A.out w (bump H (1/2)) - target p (bump H (1/2))| < 1/10) :
    H ∈ A.queries w base := by
  by_contra h
  have eq := A.stable w base (bump H (1/2)) (by
    intro T ht
    have ne : T ≠ H := by rintro rfl; contradiction
    simp [bump,ne])
  rw [← eq] at b
  exact separated hn hh p _ a b

theorem deterministic (hn : 4 ≤ Fintype.card V) (w : Ω)
    (ok : ∀ F, NormalizedMonotone F → |A.out w F - target p F| < 1/10) :
    (Fintype.card V).choose (Fintype.card V / 2) ≤ (A.queries w base).card := by
  let C := powersetCard (Fintype.card V / 2) (univ : Finset V)
  have sub : C ⊆ A.queries w base := by
    intro H hH
    have e := (mem_powersetCard.mp hH).2
    exact hit A p hn e w (ok base base_ok)
      (ok _ (bump_ok (card_pos.mp (by omega)) (by norm_num) (by norm_num)))
  simpa [C] using card_le_card sub

/-- On the modular oracle alone, the expected number of distinct queries is at least
one third of the central binomial coefficient. Integrability here expresses measurability
of bounded success indicators and of the bounded distinct-query count. -/
theorem randomized [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 4 ≤ Fintype.card V)
    (ok : ∀ F, NormalizedMonotone F → Integrable (success A p F) μ ∧
      2/3 ≤ ∫ w, success A p F w ∂μ)
    (cost : Integrable (fun w => ((A.queries w base).card : ℝ)) μ) :
    ((Fintype.card V).choose (Fintype.card V / 2) : ℝ) / 3 ≤
      ∫ w, ((A.queries w base).card : ℝ) ∂μ := by
  classical
  let C := powersetCard (Fintype.card V / 2) (univ : Finset V)
  let f (H : Finset V) (w : Ω) :=
    success A p base w + success A p (bump H (1/2)) w - 1
  obtain ⟨ha,pa⟩ := ok base base_ok
  have step (H : Finset V) (hH : H ∈ C) :
      Integrable (f H) μ ∧ 1/3 ≤ ∫ w, f H w ∂μ := by
    have e := (mem_powersetCard.mp hH).2
    obtain ⟨hb,pb⟩ := ok (bump H (1/2))
      (bump_ok (card_pos.mp (by omega)) (by norm_num) (by norm_num))
    refine ⟨(ha.add hb).sub (integrable_const _), ?_⟩
    unfold f
    have hab : Integrable (fun w => success A p base w + success A p (bump H (1/2)) w) μ :=
      ha.add hb
    rw [integral_sub hab (integrable_const (1:ℝ)),integral_add ha hb,integral_const]
    simp only [probReal_univ,one_smul]
    linarith
  have pt (w : Ω) : ∑ H ∈ C, f H w ≤ ((A.queries w base).card : ℝ) := by
    calc
      _ ≤ ∑ H ∈ C, if H ∈ A.queries w base then (1:ℝ) else 0 := by
        refine sum_le_sum fun H hH => ?_
        have h := hit A p hn (mem_powersetCard.mp hH).2 w
        unfold f success
        split_ifs <;> norm_num1
        all_goals grind
      _ ≤ _ := by
        rw [sum_boole]
        exact_mod_cast card_le_card (show C.filter (· ∈ A.queries w base) ⊆ A.queries w base
          from fun _ h => (mem_filter.mp h).2)
  have hi := fun H hH => (step H hH).1
  calc
    _ = ∑ _H ∈ C, (1:ℝ)/3 := by simp [C]; ring
    _ ≤ ∑ H ∈ C, ∫ w, f H w ∂μ := sum_le_sum fun H h => (step H h).2
    _ = ∫ w, ∑ H ∈ C, f H w ∂μ := (integral_finsetSum C hi).symm
    _ ≤ _ := integral_mono (integrable_finsetSum C hi) cost pt

inductive Test | ratios | unions | loss

def sign : Test → ℝ
  | .unions => -1/2
  | _ => 1/2

def passes (Q : ℕ → Finset V) (k : ℕ) (F : Val V) : Test → Prop
  | .ratios => RunSubmodRatio F Q k k 1
  | .unions => RunSuperadd F Q k k 1
  | .loss => RunCurvStart F Q k k 0

omit [Fintype V] in
theorem passes_base (Q : ℕ → Finset V) (k : ℕ) (t : Test) : passes Q k base t := by
  cases t with
  | ratios =>
    intro i _ T hd _
    have h := fun j (hj : j ∈ T) => base_gain (disjoint_right.mp hd hj)
    rw [sum_congr rfl h]
    simp [base,card_union_of_disjoint hd]
  | unions =>
    intro i _ T _ _
    simp [base_gain,base]
  | loss =>
    intro i _ j _ U h hj _
    simp [base_gain hj,base_gain (show j ∉ runA Q i from fun a => hj (h a))]

omit [Fintype V] in
theorem fails_bump (Q : ℕ → Finset V) {k : ℕ} (hk : 2 ≤ k)
    {a : V} (ha : a ∈ Q 0) (hn : a ∉ H) (hc : H.card = k) (t : Test) :
    ¬ passes Q k (bump H (sign t)) t := by
  have e : ∅ ≠ H := by intro h; rw [← h,card_empty] at hc; omega
  have g (r : ℝ) (j : V) : gain (bump H r) ∅ j = 1 := by
    have u : ({j} : Finset V) ≠ H := by intro h; rw [← h,card_singleton] at hc; omega
    rw [spike_gain (notMem_empty j)]
    simp [u,e]
  intro h
  cases t with
  | ratios =>
    have w := h 0 (by omega) H (by simp [runA]) hc.le
    simp only [runA] at w
    rw [sum_congr rfl (fun j _ => g _ j)] at w
    norm_num [sign,bump,base,e] at w
  | unions =>
    have w := h 0 (by omega) H (by simp [runA]) (by simp [runA,hc])
    rw [sum_congr rfl (fun j _ => g _ j)] at w
    norm_num [sign,bump,base,e] at w
  | loss =>
    have w := h 0 (by omega) a ha H (by simp [runA]) hn (by simp [runA,hc])
    have u : insert a H ≠ H := fun h => hn (h ▸ mem_insert_self a H)
    simp only [runA,g,spike_gain hn] at w
    norm_num [u,sign] at w

omit [Fintype V] in
/-- The same singleton run is legal for either perturbation. -/
theorem same_run {a : V} (hn : a ∉ H) (hc : 2 ≤ H.card)
    (S : Finset V) (hs : S = ∅ ∨ a ∈ S) (j : V) (hj : j ∉ S) (r : ℝ) :
    gain (bump H r) S j = 1 := by
  rw [spike_gain hj]
  rcases hs with rfl | h
  · have u : ({j} : Finset V) ≠ H := by intro h; rw [← h,card_singleton] at hc; omega
    have e : ∅ ≠ H := by intro h; rw [← h,card_empty] at hc; omega
    simp [u,e]
  · have e : S ≠ H := fun z => hn (z ▸ h)
    have u : insert j S ≠ H := fun z => hn (z ▸ mem_insert_of_mem h)
    simp [u,e]

theorem run_cost (Q : ℕ → Finset V) {k : ℕ} (hk : 2 ≤ k)
    {a : V} (ha : a ∈ Q 0) (t : Test) (w : Ω)
    (ok : ∀ F, NormalizedMonotone F → (A.out w F = 1 ↔ passes Q k F t)) :
    (Fintype.card V - 1).choose k ≤ (A.queries w base).card := by
  let C := powersetCard k (univ.erase a)
  have sub : C ⊆ A.queries w base := by
    intro H h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    have hn : a ∉ H := fun m => notMem_erase a univ (hs m)
    have hb := bump_ok (H := H) (card_pos.mp (by omega)) (r := sign t)
      (by cases t <;> norm_num [sign]) (by cases t <;> norm_num [sign])
    by_contra hq
    have e := A.stable w base (bump H (sign t)) (by
      intro T ht
      have ne : T ≠ H := by rintro rfl; contradiction
      simp [bump,ne])
    apply fails_bump Q hk ha hn hc t
    apply (ok _ hb).mp
    rw [← e]
    exact (ok _ base_ok).mpr (passes_base Q k t)
  simpa [C,card_erase_of_mem] using card_le_card sub

end WeaklyModularCurvature.Oracle
