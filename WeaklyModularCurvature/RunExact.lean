import WeaklyModularCurvature.Clipped

/-! # Attainment with the three best run constants (Proposition 2) -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.RunExact
open Clipped JT
variable {q l : ℕ} {g r c : ℝ}

abbrev Item (q l : ℕ) := Fin (q * l) ⊕ (Fin l × Fin q)

def rows (q l : ℕ) : Finset (Item q l) := univ.image Sum.inl

def batch (q l i : ℕ) : Finset (Item q l) :=
  if hi : i < l then univ.image (fun a : Fin q => Sum.inr (⟨i, hi⟩, a)) else ∅

lemma mem_batch {i : ℕ} (hi : i < l) (x : Item q l) :
    x ∈ batch q l i ↔ ∃ a : Fin q, Sum.inr (⟨i, hi⟩, a) = x := by
  simp [batch, hi]

lemma rows_card (q l : ℕ) : (rows q l).card = q * l := by
  simp [rows, card_image_of_injective _ Sum.inl_injective]


lemma lower_power {x c : ℝ} (hx1 : x ≤ 1) (h : (l:ℝ)*x ≤ 1-c) :
    c ≤ (1-x)^l := by
  have aux : ∀ i : ℕ, 1-i*x ≤ (1-x)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg x)]
  linarith [aux l]

def make (hq : 2 ≤ q) (hl : 0 < l) (hg : 0 < g) (hg1 : g ≤ 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hc : 0 ≤ c) (hf : c*(q-1:ℝ) ≤ r*q-1)
    : Data (Item q l) q l g r c 1 := by
  let k : ℝ := ↑(q*l:ℕ)
  have hk : 2 ≤ k := by
    have : 2 ≤ q*l := le_trans hq (Nat.le_mul_of_pos_right q hl)
    dsimp [k]; exact_mod_cast this
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hlp : (0:ℝ) < l := by exact_mod_cast hl
  have hcr : c ≤ r := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q-1 by linarith)
    linarith
  let p := g/k
  have hp : 0 < p := div_pos hg hk0
  have hpk : p*k = g := div_mul_cancel₀ _ hk0.ne'
  let x := (1-c/r)*(g*r/l)
  have ee : x = p * (r*q-c*q) := by
    dsimp [x,p,k]; push_cast; field_simp
  have hx : 0 ≤ x := by
    rw [ee]
    exact mul_nonneg hp.le (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcr hqp.le))
  have hx2 : (l:ℝ)*x ≤ 1-c := by
    have e : (l:ℝ)*x = g*(r-c) := by dsimp [x]; field_simp
    rw [e]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hcr) hg1]
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hx1 : x ≤ 1 := by nlinarith
  let w : ℕ → ℝ := fun i => (1-x)^i
  refine {
    O := rows q l
    Q := batch q l
    b := (r*q-1)/(q-1:ℝ)
    p := p
    d := (1-p)/(k-1)
    w := w
    u := fun i => p*w i
    hg := hg
    hg1 := hg1
    hr := hr
    hr1 := hr1
    hc := hc
    hcb := (le_div_iff₀ (by linarith : (0:ℝ) < q-1)).mpr hf
    hbr := (div_le_iff₀ (by linarith : (0:ℝ) < q-1)).mpr (by linarith)
    hb0 := zero_le_one
    hbeta := le_rfl
    hp := hp
    hpd := (le_div_iff₀ hk1).mpr (by linarith)
    hinv := by simpa using hp.le
    norm := hpk
    last := ?_
    full := ?_
    hq := by omega
    hl := hl
    co := rows_card q l
    cq := ?_
    dis := ?_
    sep := ?_
    uw := ?_
    w0 := by simp [w]
    wl := lower_power hx1 hx2
    diff := ?_ }
  · change (1-p)/(k-1)*k+(p-(1-p)/(k-1))=1
    field_simp; ring
  · have hh : (q:ℝ)-1 ≠ 0 := by linarith
    field_simp; ring
  · intro i hi
    rw [batch, dite_eq_left hi, card_image_of_injective]
    · simp
    · intro a b h
      simpa using h
  · intro i hi
    apply disjoint_right.mpr
    intro x hx
    obtain ⟨a, rfl⟩ := (mem_batch hi x).mp hx
    simp [rows]
  · intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, rfl⟩ := (mem_batch hi x).mp hx
    obtain ⟨b, he⟩ := (mem_batch hj _).mp hy
    have hji : (⟨j, hj⟩ : Fin l) = ⟨i, hi⟩ := congrArg Prod.fst ((Sum.inr.inj he))
    exact hn (congrArg (fun x : Fin l => x.val) hji.symm)
  · intro i hi
    exact ⟨mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hx1) _),le_rfl⟩
  · intro i hi
    dsimp [w]
    rw [pow_succ,ee]
    ring


lemma delta_phi (a h : ℝ) (i : ℕ) :
    phi a h (i+1) = phi a h i + h*(1-a*h)^i := by
  rw [phi_succ]
  unfold phi
  split_ifs with e
  · subst a; simp; ring
  · field_simp; ring

variable {V : Type} [DecidableEq V]

lemma sum_opt (D : Data V q l g r c 1) :
    (∑ j ∈ D.O, gain D.f ∅ j) = g := by
  trans ∑ _j ∈ D.O, D.p
  · refine sum_congr rfl fun j hj => ?_
    have hm : ∀ i < l, j ∉ D.Q i := fun i hi => disjoint_left.mp (D.dis i hi) hj
    rw [D.gain_formula ∅ (by simp),sum_eq_zero (fun i hi => by simp [hm i (mem_range.mp hi)])]
    simp [Data.C,cnt,hj,block,shape]
  · rw [sum_const,nsmul_eq_mul,D.co,mul_comm,D.norm]

lemma sharp_drop (D : Data V q l g r c 1) (hu : D.u 0 = D.p)
    {a : V} (ha : a ∈ D.Q 0) : gain D.f D.O a = c*D.p := by
  have hn := disjoint_right.mp (D.dis 0 D.hl) ha
  rw [D.gain_formula D.O hn,ite_eq_right hn,mul_zero,mul_zero,zero_add,
    sum_eq_single_of_mem 0 (mem_range.mpr D.hl)]
  · simp [Data.val,D.hO,D.w0,hu,ha,mul_comm]
  · intro k hk hne
    have hm := disjoint_right.mp (D.sep k (mem_range.mp hk) 0 D.hl hne) ha
    simp [hm]

lemma sum_round (D : Data V q l g r c 1) {i : ℕ} (hi : i < l) :
    (∑ j ∈ D.Q i, gain D.f (runA D.Q i) j) = g/l * D.w i := by
  have hl : (0:ℝ) < l := by exact_mod_cast D.hl
  have nn := D.norm
  push_cast at nn
  rw [sum_congr rfl (fun _ hj => D.hit_gain le_rfl hi hj),sum_const,nsmul_eq_mul,D.cq i hi]
  have e : (q:ℝ)*D.p = g/l := by rw [eq_div_iff hl.ne']; linarith
  rw [← mul_assoc,e]


lemma best_constants (D : Data V q l g r c 1) (hu : D.u 0 = D.p)
    (hw : ∀ i, D.w i = (1-(1-c/r)*(g*r/l))^i) :
    RunSubmodRatio D.f D.Q (q*l) l g ∧
    (∀ t, RunSubmodRatio D.f D.Q (q*l) l t → t ≤ g) ∧
    RunSupermodRatio D.f D.Q l r ∧
    (∀ t, RunSupermodRatio D.f D.Q l t → t ≤ r) ∧
    RunCurvStart D.f D.Q (q*l+q-1) l (1-c) ∧
    (∀ t, RunCurvStart D.f D.Q (q*l+q-1) l t → 1-c ≤ t) ∧
    (∀ i ≤ l, D.f (runA D.Q i) = phi (1-c/r) (g*r/l) i) := by
  have recu : ∀ i < l, phi (1-c/r) (g*r/l) (i+1) =
      phi (1-c/r) (g*r/l) i + g*r/l * D.w i := by
    intro i _
    rw [hw,delta_phi]
  have value := D.attained _ (phi_zero _ _) recu
  have he : ∀ i < l, r*(∑ j ∈ D.Q i, gain D.f (runA D.Q i) j) =
      D.f (runA D.Q i ∪ D.Q i) - D.f (runA D.Q i) := by
    intro i hi
    rw [sum_round D hi,← runA.eq_2,value (i+1) hi,value i hi.le,recu i hi]
    ring
  refine ⟨fun _ _ T h _ => (D.ratios _ T h).2.1,?_,fun i hi => (he i hi).le,?_,?_,?_,value⟩
  · intro t ht
    have e := ht 0 D.hl D.O (by simp [runA]) D.co.le
    simpa [runA,D.goal_value,D.f_zero,sum_opt D] using e
  · intro t ht
    have e := ht 0 D.hl
    rw [← he 0 D.hl,sum_round D D.hl,D.w0,mul_one] at e
    exact le_of_mul_le_mul_right e (div_pos D.hg (by exact_mod_cast D.hl))
  · intro i hi a _ U h hn _
    rw [sub_sub_cancel]
    exact (D.curvs _ U a h hn).1
  · intro t ht
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (D.Q 0).card by rw [D.cq 0 D.hl]; exact D.hq)
    have hn := disjoint_right.mp (D.dis 0 D.hl) ha
    have e := ht 0 D.hl a ha D.O (by simp [runA]) hn (by
      simp only [runA,sdiff_empty,D.co]
      have := D.hq
      omega)
    rw [D.hit_gain le_rfl D.hl ha,D.w0,mul_one,sharp_drop D hu ha] at e
    linarith [le_of_mul_le_mul_right e D.hp]

/-- Every feasible triple is realized as the three best run constants.
The ground type has exactly 2k elements. The same construction attains every prefix. -/
theorem attained (hq : 2 ≤ q) (hl : 0 < l) (hg : 0 < g) (hg1 : g ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hf : c*(q-1:ℝ) ≤ r*q-1) :
    Fintype.card (Item q l) = 2*(q*l) ∧
    ∃ (F : Finset (Item q l) → ℝ) (Q : ℕ → Finset (Item q l)) (O : Finset (Item q l)),
      NormalizedMonotone F ∧ O.card = q*l ∧ F O = 1 ∧
      (∀ T : Finset (Item q l), T.card ≤ q*l → F T ≤ F O) ∧
      (∀ i < l, (Q i).card = q) ∧ (∀ i < l, Disjoint (Q i) (runA Q i)) ∧
      (∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) ∧
      RunSubmodRatio F Q (q*l) l g ∧ (∀ t, RunSubmodRatio F Q (q*l) l t → t ≤ g) ∧
      RunSupermodRatio F Q l r ∧ (∀ t, RunSupermodRatio F Q l t → t ≤ r) ∧
      RunCurvStart F Q (q*l+q-1) l (1-c) ∧ (∀ t, RunCurvStart F Q (q*l+q-1) l t → 1-c ≤ t) ∧
      (∀ i ≤ l, F (runA Q i) = phi (1-c/r) (g*r/l) i) := by
  let D := make hq hl hg hg1 hr hr1 hc hf
  have hu : D.u 0 = D.p := by
    change D.p * D.w 0 = D.p
    rw [D.w0,mul_one]
  refine ⟨by simp [Item,Nat.mul_comm l q,two_mul], D.f,D.Q,D.O,⟨D.f_zero,D.mono⟩,D.co,
    D.goal_value,D.optimal,D.cq,fun i hi => (D.future le_rfl hi).symm,?_,
    best_constants D hu (fun _ => rfl)⟩
  intro i hi a ha b hb _
  rw [D.hit_gain (le_refl i) hi ha]
  exact D.marginal_le hi hb

end WeaklyModularCurvature.RunExact

