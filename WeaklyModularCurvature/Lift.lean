import WeaklyModularCurvature.Lottery
import WeaklyModularCurvature.Orbit

/-! # Lifting deterministic small block constructions to all rounds -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Triples
open Completion

variable {V : Type} [DecidableEq V] {N : ℕ}

def price (w last : ℝ) (x : Fin N → ℝ) (i : ℕ) :=
  if h : i < N then w*x ⟨i,h⟩ else last

/-- The deterministic copy on slots selected by the inclusion vector x.
Last batch is appended to every copy. Outside labels are partitioned
into future greedy items and comparator items. -/
structure Copy (Q : ℕ → Finset V) (O : Finset V) (g h c β p w last q r : ℝ)
    (x : Fin N → ℝ) (F : Finset V → ℝ) : Prop where
  valid : Valid F g h c β
  goal : F O = 1
  cost : F (runA Q (N+1)) = q*r*∑ i ∈ range (N+1), price w last x i
  hit : ∀ i ≤ N, ∀ a ∈ Q i, gain F (runA Q i) a = price w last x i
  later : ∀ i j, i ≤ j → j ≤ N → ∀ a ∈ Q j,
    gain F (runA Q i) a ≤ price w last x j
  comp : ∀ i ≤ N, ∀ a ∈ O, gain F (runA Q i) a ≤
    p*(1-q*(r-c)*∑ j ∈ range i, price w last x j)

variable {Q : ℕ → Finset V} {O : Finset V} {g h c β p w last q r : ℝ}

lemma mix_valid {F G : Finset V → ℝ} (hf : Valid F g h c β) (hg : Valid G g h c β)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Valid (fun S => t*F S+(1-t)*G S) g h c β := by
  have zero : Valid (fun _ : Finset V => (0:ℝ)) g h c β := by
    constructor <;> intros <;> simp [WeaklyDRSubmodular,WeaklyDRSupermodular,SupermodRatioAll,gain]
  have scale : Valid (fun S => t*F S) g h c β := by
    simpa using join zero hf t ht
  exact join scale hg (1-t) (by linarith)

/-- Averaging preserves every constraint including the prefix comparisons. -/
theorem combine {n : ℕ}
    (small : ∀ S : Finset (Fin N), S.card ≤ n →
      ∃ F, Copy Q O g h c β p w last q r (fun i => if i ∈ S then 1 else 0) F)
    (x : Fin N → ℝ) (lot : Lottery n x) :
    ∃ F, Copy Q O g h c β p w last q r x F := by
  induction lot with
  | pick S hs => exact small S hs
  | @mix x y t ht ht' _ _ ih ik =>
    obtain ⟨F,f⟩ := ih
    obtain ⟨G,k⟩ := ik
    let z := fun i => t*x i + (1-t)*y i
    let H := fun S => t*F S+(1-t)*G S
    have e (i : ℕ) : price w last z i = t*price w last x i + (1-t)*price w last y i := by
      unfold price z
      split <;> ring
    have u (i : ℕ) : ∑ j ∈ range i, price w last z j =
        t*(∑ j ∈ range i, price w last x j)+(1-t)*(∑ j ∈ range i, price w last y j) := by
      simp only [e,sum_add_distrib,mul_sum]
    have a (S : Finset V) (i : V) :
        gain H S i = t*gain F S i+(1-t)*gain G S i := by unfold gain H; ring
    change ∃ H, Copy Q O g h c β p w last q r z H
    refine ⟨H,mix_valid f.valid k.valid ht ht',?_,?_,?_,?_,?_⟩
    · simp [H,f.goal,k.goal]
    · unfold H
      rw [u,f.cost,k.cost]; ring
    · intro i hi b hb
      rw [a,e,f.hit i hi b hb,k.hit i hi b hb]
    · intro i j ij hj b hb
      rw [a,e]
      exact add_le_add (mul_le_mul_of_nonneg_left (f.later i j ij hj b hb) ht)
        (mul_le_mul_of_nonneg_left (k.later i j ij hj b hb) (by linarith))
    · intro i hi b hb
      rw [a,u]
      linarith only [mul_le_mul_of_nonneg_left (f.comp i hi b hb) ht,
        mul_le_mul_of_nonneg_left (k.comp i hi b hb) (sub_nonneg.mpr ht')]

lemma telescope (d p : ℝ) (i : ℕ) :
    1-d*(∑ j ∈ range i, p*(1-d*p)^j) = (1-d*p)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    linarith

/-- Given deterministic copies for subsets of at most n rounds, the two
capacity inequalities yield an actual legal run at the geometric value.
The underlying ground set and the number of rounds are arbitrary. -/
theorem attain {n : ℕ} (hp : 0 ≤ p) (hw : 0 < w) (pw : p ≤ w)
    (hz : 0 ≤ 1-q*(r-c)*p) (hz1 : 1-q*(r-c)*p ≤ 1)
    (cap : ∑ i : Fin N, p*(1-q*(r-c)*p)^i.val ≤ n*w)
    (parts : ∀ i ≤ N, ∀ b, b ∉ runA Q i → b ∈ O ∨ ∃ j, i ≤ j ∧ j ≤ N ∧ b ∈ Q j)
    (small : ∀ S : Finset (Fin N), S.card ≤ n →
      ∃ F, Copy Q O g h c β p w (p*(1-q*(r-c)*p)^N) q r
        (fun i => if i ∈ S then 1 else 0) F) :
    ∃ F, Valid F g h c β ∧ F O = 1 ∧
      F (runA Q (N+1)) = q*r*∑ i ∈ range (N+1), p*(1-q*(r-c)*p)^i ∧
      (∀ i ≤ N, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) := by
  let z := 1-q*(r-c)*p
  let x := fun i : Fin N => p*z^i.val/w
  have lot : Lottery n x := by
    apply lottery
    · intro i
      exact ⟨div_nonneg (mul_nonneg hp (pow_nonneg hz _)) hw.le,
        (div_le_one hw).mpr ((mul_le_of_le_one_right hp
          (pow_le_one₀ hz hz1)).trans pw)⟩
    · unfold x
      rw [← sum_div,div_le_iff₀ hw]
      exact cap
  obtain ⟨F,f⟩ := combine small x lot
  have pr (i : ℕ) (hi : i ≤ N) : price w (p*z^N) x i = p*z^i := by
    unfold price x
    split
    · field_simp
    · rw [show i = N by omega]
  have ps (i : ℕ) (hi : i ≤ N+1) :
      ∑ j ∈ range i, price w (p*z^N) x j = ∑ j ∈ range i, p*z^j := by
    exact sum_congr rfl (fun j hj => pr j (by have := mem_range.mp hj; omega))
  refine ⟨F,f.valid,f.goal, f.cost.trans (congrArg (fun u => q*r*u) (ps _ le_rfl)),?_⟩
  intro i hi a ha b hb
  rw [f.hit i hi a ha,pr i hi]
  rcases parts i hi b hb with hO|⟨j,ij,hj,bj⟩
  · have u := f.comp i hi b hO
    rw [ps i (by omega)] at u
    exact u.trans_eq (congrArg (fun v => p*v) (telescope (q*(r-c)) p i))
  · exact (f.later i j ij hj b bj).trans ((pr j hj).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz1 ij) hp))

end WeaklyModularCurvature.Triples
