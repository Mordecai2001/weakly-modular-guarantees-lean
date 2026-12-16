import WeaklyModularCurvature.Panel
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix
noncomputable section

variable {V : Type} [DecidableEq V] {q d N : ℕ}
def samples (q d : ℕ) := (univ : Finset (Fin q)).powersetCard d

def pick (N : ℕ) (T : Finset (Fin q)) (a : Fin q) (i : ℕ) (v : ℝ) :=
  if i < N then if a ∈ T then v*q/T.card else 0 else v

lemma uniform (hd : 0 < d) (dq : d ≤ q) (a : Fin q) (N i : ℕ) (v : ℝ) :
    ∑ T ∈ samples q d, ((samples q d).card:ℝ)⁻¹ * pick N T a i v = v := by
  let P := samples q d
  have nz : (0:ℝ) < P.card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simpa using dq))
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  by_cases il : i < N
  · have e : (P.filter fun T => a ∈ T).card*q = P.card*d := by
      have ct := card_filter_powersetCard_subset {a} (univ : Finset (Fin q)) d
        (subset_univ _) (by rw [card_singleton]; exact hd)
      simp only [singleton_subset_iff,card_univ,Fintype.card_fin,card_singleton] at ct
      have c : (P.filter fun T => a ∈ T).card = Nat.choose (q-1) (d-1) := ct
      rw [c,show P.card = q.choose d by simp [P,samples,card_powersetCard],mul_comm]
      have eq := Nat.add_one_mul_choose_eq (q-1) (d-1)
      rwa [Nat.sub_add_cancel (le_trans hd dq),Nat.sub_add_cancel hd] at eq
    rw [sum_congr rfl (show ∀ T ∈ P, (P.card:ℝ)⁻¹ * pick N T a i v =
      if a ∈ T then (P.card:ℝ)⁻¹*(v*q/d) else 0 by
        intro T t; simp [pick,il,(mem_powersetCard.mp t).2,mul_ite])]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have E := congrArg (fun k : ℕ => (k:ℝ)) e
    push_cast at E
    field_simp
    linarith only [congrArg (fun t => v*t) E]
  · change (∑ T ∈ P, (P.card:ℝ)⁻¹ * pick N T a i v) = v
    simp only [pick,if_neg il,sum_const,nsmul_eq_mul]
    field_simp

/-- B and D are the two endpoint arrays on labeled representatives
(including the independent final block in both). H is the comparator. -/
structure Sample (Q : ℕ → Finset V) (O : Finset V) (idx : V → Fin q)
    (g h c β p w last r : ℝ) (x : Fin N → ℝ)
    (T : Finset (Fin q)) (B D H : Fn V) : Prop where
  panel : Panel B D H g h c β
  comparator : H O = 1
  row0 : D O = 0
  empty : ∀ i ≤ N+1, H (runA Q i) = 0
  cost : B (runA Q (N+1)) = q*r*∑ i ∈ range (N+1), price w last x i
  total : ∀ i ≤ N, B (runA Q i)-D (runA Q i) =
    q*(r-c)*∑ j ∈ range i, price w last x j
  self : ∀ i ≤ N, ∀ a ∈ Q i,
    gain B (runA Q i) a = pick N T (idx a) i (price w last x i)
  later : ∀ i j, i ≤ j → j ≤ N → ∀ a ∈ Q j,
    gain B (runA Q i) a ≤ pick N T (idx a) j (price w last x j)
  other : ∀ i j, i ≤ j → j ≤ N → ∀ a ∈ Q j, gain H (runA Q i) a = 0
  row : ∀ i ≤ N, ∀ a ∈ O, gain H (runA Q i) a = p ∧ gain B (runA Q i) a = 0

variable {Q : ℕ → Finset V} {O : Finset V} {idx : V → Fin q}
  {g h c β p w last r : ℝ} {x : Fin N → ℝ}

theorem sample_copy (hd : 0 < d) (dq : d ≤ q) (hc : 0 ≤ c) (hb : β ≤ 1)
    (B D H : Finset (Fin q) → Fn V)
    (small : ∀ T ∈ samples q d, Sample Q O idx g h c β p w last r x T (B T) (D T) (H T)) :
    ∃ F, Copy Q O g h c β p w last q r x F := by
  let P := samples q d
  let z := (P.card:ℝ)⁻¹
  let f := fun T => joint (B T) (D T) (H T)
  let F := fun A => ∑ T ∈ P, z*f T A
  have nz : (0:ℝ) < P.card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simpa using dq))
  have unit (a : ℝ) : (∑ _T ∈ P, z*a) = a := by
    rw [sum_const,nsmul_eq_mul]; unfold z; field_simp
  have gm (i) (hi : i ≤ N) (a) :
      gain F (runA Q i) a = ∑ T ∈ P, z*(gain (B T) (runA Q i) a +
        (1-q*(r-c)*∑ j ∈ range i, price w last x j)*gain (H T) (runA Q i) a) := by
    unfold gain F
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro T ht
    have t := small T ht
    rw [← mul_sub]
    change z*gain (joint (B T) (D T) (H T)) (runA Q i) a = _
    rw [t.panel.marginal,t.empty i (by omega),t.total i hi]
    simp [blend,gain,t.empty i (by omega)]
  refine ⟨F,weighted P f (fun _ => z) (fun _ _ => by unfold z; positivity)
    (fun T ht => (small T ht).panel.valid hc hb),?_,?_,?_,?_,?_⟩
  · refine (sum_congr rfl ?_).trans (unit 1)
    intro T ht
    have t := small T ht
    simp [f,joint,t.comparator,t.row0]
  · refine (sum_congr rfl ?_).trans (unit _)
    intro T ht
    have t := small T ht
    simp [f,joint,t.empty _ le_rfl,t.cost]
  · intro i hi a ha
    rw [gm i hi]
    refine (sum_congr rfl ?_).trans (uniform hd dq (idx a) N i _)
    intro T ht
    have t := small T ht
    simp [t.other i i le_rfl hi a ha,t.self i hi a ha,z,P]
  · intro i j ij hj a ha
    rw [gm i (ij.trans hj)]
    refine (sum_le_sum ?_).trans_eq (uniform hd dq (idx a) N j _)
    intro T ht
    have t := small T ht
    rw [t.other i j ij hj a ha,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (t.later i j ij hj a ha) (by positivity)
  · intro i hi a ha
    rw [gm i hi]
    apply le_of_eq
    refine (sum_congr rfl ?_).trans (unit _)
    intro T ht
    obtain ⟨e,v⟩ := (small T ht).row i hi a ha
    rw [e,v]; ring

end
end WeaklyModularCurvature.Triples
