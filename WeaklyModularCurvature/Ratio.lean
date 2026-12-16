import WeaklyModularCurvature.Classes
import WeaklyModularCurvature.Credit

/-! # Computing the empty-base ratio by nested submodular minimizations -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Ratio
variable {V : Type} [DecidableEq V]
variable (F : Finset V → ℝ)

def weight (T : Finset V) : ℝ := ∑ i ∈ T, F {i}
def obj (u : ℝ) (T : Finset V) : ℝ := F T - u * weight F T
def Minimizes (u : ℝ) (T : Finset V) := ∀ U, obj F u T ≤ obj F u U
def Best (u : ℝ) := IsGreatest {x : ℝ | x ≤ 1 ∧ ∀ T, x * weight F T ≤ F T} u

def Sub (F : Finset V → ℝ) : Prop :=
  ∀ T U, F (T ∪ U) + F (T ∩ U) ≤ F T + F U

lemma weight_union (T U : Finset V) :
    weight F (T ∪ U) + weight F (T ∩ U) = weight F T + weight F U :=
  sum_union_inter

theorem subproblem (hs : Sub F) (u : ℝ) : Sub (obj F u) := by
  intro T U
  unfold obj
  linarith [hs T U, congrArg (u * ·) (weight_union F T U)]

variable (pos : ∀ i, 0 < F {i})

omit [DecidableEq V] in
include pos in
lemma weight_pos {T : Finset V} (hT : T.Nonempty) : 0 < weight F T :=
  sum_pos (fun i _ => pos i) hT

include pos in
theorem nested (hs : Sub F) {T U : Finset V} {u v : ℝ}
    (ht : Minimizes F u T) (hu : Minimizes F v U) (lt : v < u)
    (z : obj F v T = 0) (neg : obj F v U < 0) : U ⊂ T := by
  have a := ht (T ∪ U)
  have b := hu (T ∩ U)
  unfold obj at a b
  have e := weight_union F T U
  have le : weight F (T ∪ U) ≤ weight F T := by
    by_contra! h
    have p := mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)
    rw [show weight F (T ∩ U) = weight F T + weight F U - weight F (T ∪ U) by linarith] at b
    nlinarith [hs T U]
  have sub : U ⊆ T := by
    intro i hi
    by_contra hn
    have s : T ⊆ T ∪ U := subset_union_left
    have p := weight_pos F pos (show ((T ∪ U) \ T).Nonempty from
      ⟨i,mem_sdiff.mpr ⟨mem_union_right _ hi,hn⟩⟩)
    have w : weight F ((T ∪ U) \ T) + weight F T = weight F (T ∪ U) := sum_sdiff s
    linarith
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => by subst U; linarith⟩

/-- One call at each constructor, counting the final zero test. -/
inductive Calls : ℝ → ℝ → ℕ → Prop
  | done {u T} : Minimizes F u T → obj F u T = 0 → Calls u u 1
  | step {u T r n} : Minimizes F u T → obj F u T < 0 →
      Calls (F T / weight F T) r n → Calls u r (n+1)

variable [Fintype V]

include pos in
lemma solve (hs : Sub F) (h0 : F ∅ = 0) (m : ℕ) (u : ℝ)
    (upper : ∀ x, x ≤ 1 → (∀ T, x * weight F T ≤ F T) → x ≤ u)
    (u1 : u ≤ 1) (cap : ∀ T, Minimizes F u T → obj F u T < 0 → T.card ≤ m) :
    ∃ r c, Calls F u r c ∧ c ≤ m+1 ∧ Best F r := by
  obtain ⟨T,_,ht⟩ := exists_min_image univ (obj F u) univ_nonempty
  have h : Minimizes F u T := fun U => ht U (mem_univ _)
  have z : obj F u ∅ = 0 := by simp [obj,weight,h0]
  rcases lt_or_eq_of_le ((h ∅).trans_eq z) with neg|eq
  · have ne : T.Nonempty := nonempty_iff_ne_empty.mpr (by intro a; subst T; linarith)
    have p := weight_pos F pos ne
    let v := F T / weight F T
    have lt : v < u := (div_lt_iff₀ p).mpr (sub_neg.mp neg)
    have ev : obj F v T = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ p.ne').symm
    have tc := cap T h neg
    have mp := ne.card_pos
    have hu : ∀ x, x ≤ 1 → (∀ U, x * weight F U ≤ F U) → x ≤ v :=
      fun _ _ w => (le_div_iff₀ p).mpr (w T)
    have bound : ∀ U, Minimizes F v U → obj F v U < 0 → U.card ≤ m-1 := by
      intro U hU nU
      have := card_lt_card (nested F pos hs h hU lt ev nU)
      omega
    obtain ⟨r,c,w,hc,b⟩ := solve hs h0 (m-1) v hu (lt.le.trans u1) bound
    exact ⟨r,c+1,.step h neg w,by omega,b⟩
  · exact ⟨u,1,.done h eq,by omega,⟨u1,fun U => sub_nonneg.mp (eq ▸ h U : 0 ≤ obj F u U)⟩,
      fun _ hx => upper _ hx.1 hx.2⟩
termination_by m
decreasing_by omega

include pos in
theorem compute (hs : Sub F) (h0 : F ∅ = 0) :
    ∃ r c, Calls F 1 r c ∧ c ≤ Fintype.card V + 1 ∧ Best F r :=
  solve F pos hs h0 _ _ (fun _ h _ => h) le_rfl (fun T _ _ => card_le_univ T)

/-- All finite cuts in the coverage network have the covered points on the source side.
The cheapest such cut places precisely the covered points there. -/
theorem cut {P : Type} [DecidableEq P] (covers : V → Finset P)
    (cost : P → ℝ) (hc : ∀ i, 0 ≤ cost i)
    (hF : ∀ T, F T = ∑ i ∈ T.biUnion covers, cost i) (u : ℝ) (T : Finset V) :
    IsLeast {x : ℝ | ∃ U : Finset P, T.biUnion covers ⊆ U ∧
      x = u * weight F (univ \ T) + ∑ i ∈ U, cost i}
      (u * weight F univ + obj F u T) := by
  have a : weight F (univ \ T) + weight F T = weight F univ := sum_sdiff (subset_univ _)
  have e : u * weight F univ + obj F u T =
      u * weight F (univ \ T) + ∑ i ∈ T.biUnion covers, cost i := by
    unfold obj
    rw [hF T,← a]
    ring
  refine ⟨⟨_,Subset.rfl,e⟩,?_⟩
  rintro x ⟨U,hU,rfl⟩
  rw [e]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hU (fun i _ _ => hc i))

/-- Diminishing returns reduces curvature testing to singleton and leave-one-out gains. -/
theorem curvature (h : WeaklyDRSubmodular F 1) {r : ℝ} (hr : 0 ≤ r) :
    WeaklyDRSupermodular F r ↔
      ∀ i, r * gain F ∅ i ≤ gain F (univ.erase i) i := by
  constructor
  · exact fun a i => a _ _ i (empty_subset _) (notMem_erase _ _)
  intro a S U i hs hi
  have x := h ∅ S i (empty_subset _) (fun m => hi (hs m))
  have y := h U (univ.erase i) i (subset_erase.mpr ⟨subset_univ _,hi⟩) (notMem_erase _ _)
  rw [one_mul] at x y
  exact (mul_le_mul_of_nonneg_left x hr).trans ((a i).trans y)

/- Marginal checks directly on the recorded data, omitting zero denominators. -/
omit [Fintype V] in
theorem recorded (h : NormalizedMonotone F) (Q : ℕ → Finset V) (l : ℕ) (r b : ℝ) :
    (RunSupermodRatio F Q l r ↔ ∀ i < l,
      0 < ∑ j ∈ Q i, gain F (runA Q i) j →
      r ≤ (F (runA Q i ∪ Q i) - F (runA Q i)) / ∑ j ∈ Q i, gain F (runA Q i) j) ∧
    (RunInvCurvStart F Q l b ↔ ∀ i < l, ∀ t ∈ Q i, 0 < gain F (runA Q i) t →
      1-b ≤ gain F ∅ t / gain F (runA Q i) t) := by
  have nn (S : Finset V) (i : V) : 0 ≤ gain F S i :=
    sub_nonneg.mpr (h.2 _ _ (subset_insert _ _))
  refine ⟨⟨fun x i hi p => (le_div_iff₀ p).mpr (x i hi),?_⟩,
    ⟨fun x i hi t ht p => (le_div_iff₀ p).mpr (x i hi t ht),?_⟩⟩
  · intro x i hi
    rcases (sum_nonneg (s := Q i) (fun j _ => nn (runA Q i) j)).eq_or_lt with e|p
    · rw [← e,mul_zero]; exact sub_nonneg.mpr (h.2 _ _ subset_union_left)
    exact (le_div_iff₀ p).mp (x i hi p)
  · intro x i hi t ht
    rcases (nn (runA Q i) t).eq_or_lt with e|p
    · rw [← e,mul_zero]; exact nn _ _
    exact (le_div_iff₀ p).mp (x i hi t ht p)

omit [Fintype V] in
theorem common (h : NormalizedMonotone F) (Q : ℕ → Finset V) (k l : ℕ) {r u : ℝ}
    (a : RunSupermodRatio F Q l r) (b : ∀ T, u * weight F T ≤ F T) :
    RunSupermodRatio F Q l (min r u) ∧ RunSuperadd F Q k l (min r u) := by
  constructor
  · intro i hi
    exact (mul_le_mul_of_nonneg_right (min_le_left r u)
      (sum_nonneg fun j _ => sub_nonneg.mpr (h.2 _ _ (subset_insert j _)))).trans (a i hi)
  · intro i _ T _ _
    simp only [gain,insert_empty_eq,h.1,sub_zero,empty_union]
    exact (mul_le_mul_of_nonneg_right (min_le_right r u)
      (sum_nonneg fun j _ => h.1 ▸ h.2 ∅ {j} (empty_subset _))).trans (b T)

end WeaklyModularCurvature.Ratio
