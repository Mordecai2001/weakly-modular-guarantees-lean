import WeaklyModularCurvature.Lottery
import WeaklyModularCurvature.Orbit

/-! # Lifting from finite blocks to labeled sets. -/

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

end WeaklyModularCurvature.Triples
