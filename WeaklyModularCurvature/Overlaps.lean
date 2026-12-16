import Mathlib

/-! A rational backward induction for singleton overlaps. A true bit
means that the next singleton belongs to the comparison set. -/
namespace WeaklyModularCurvature.Interaction
set_option maxHeartbeats 2000000
def after (k : ℕ) (s : Bool) := if s then k-1 else k
def rate20 (s : Bool) : ℕ := if s then 20 else 19

inductive Spend : List Bool → ℕ → ℝ → ℝ → Prop
  | nil (k L) : Spend [] k L 0
  | pay {ss} {k : ℕ} {L v : ℝ} (s : Bool) (p : ℝ)
    (step : 4*L ≤ 5*(k:ℝ)*p)
    (rest : Spend ss (after k s) (L-(rate20 s:ℝ)/20*p) v) :
    Spend (s::ss) k L (p+v)

/-- All possible prefixes. The terminal overlap is immaterial. -/
def patterns : ℕ → List (List Bool)
  | 0 => [[false]]
  | n+1 => (patterns n).flatMap fun p => [false::p,true::p]

theorem exhaustive (p : List Bool) : p ++ [false] ∈ patterns p.length := by
  induction p with
  | nil => simp [patterns]
  | cons s p ih =>
    rw [List.length_cons,patterns,List.cons_append,List.mem_flatMap]
    exact ⟨_,ih,by cases s <;> simp⟩

def coeff : List Bool → ℕ → ℕ × ℕ
  | [],_ => (0,1)
  | s::ss,k =>
    let z := coeff ss (after k s)
    (80*z.2+(100*k-4*rate20 s)*z.1,100*k*z.2)

def safeSteps : List Bool → ℕ → Bool
  | [],_ => true
  | s::ss,k =>
    let z := coeff ss (after k s)
    decide (0 < k) && decide (4*rate20 s ≤ 100*k) &&
      decide (rate20 s*z.1 ≤ 20*z.2) && safeSteps ss (after k s)

lemma induction_bound {p : List Bool} {k : ℕ} {L v : ℝ} (cost : Spend p k L v)
    (ok : safeSteps p k = true) :
    ((coeff p k).1:ℝ)*L ≤ ((coeff p k).2:ℝ)*v := by
  induction cost with
  | nil => simp [coeff]
  | @pay ss k L v s a step _ ih =>
    simp only [safeSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,r⟩,w⟩,rest⟩ := ok
    have b := ih rest
    let z := coeff ss (after k s)
    have d : 0 ≤ 20*(z.2:ℝ)-(rate20 s:ℝ)*z.1 := by
      exact sub_nonneg.mpr (by exact_mod_cast w)
    rw [coeff]
    dsimp only
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub r]
    push_cast
    dsimp only [z] at d
    linarith only [mul_le_mul_of_nonneg_left step d,
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)]

def verifyOverlap (m a b : ℕ) : Bool :=
  (patterns m).all fun p =>
    let z := coeff p (m+1)
    !p.contains true || (safeSteps p (m+1) && decide (0 < z.2) && decide (a*z.2 ≤ b*z.1))

theorem overlap_bound {m a b : ℕ} (ok : verifyOverlap m a b = true)
    (p : List Bool) (len : p.length = m) (hit : true ∈ p) (v : ℝ)
    (cost : Spend (p++[false]) (m+1) 1 v) : (a:ℝ) ≤ b*v := by
  have hh := List.all_eq_true.mp ok _ (show p++[false] ∈ patterns m from len ▸ exhaustive p)
  simp only [List.contains_eq_mem,List.mem_append,hit,true_or,decide_true,Bool.not_true,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨s,d⟩,r⟩ := hh
  let z := coeff (p++[false]) (m+1)
  have l : (a:ℝ)*z.2 ≤ (b:ℝ)*z.1 := by exact_mod_cast r
  have u : (z.1:ℝ) ≤ z.2*v := by simpa using induction_bound cost s
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < z.2 by exact_mod_cast d)
  linarith only [l,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) b)]

theorem overlap4 : verifyOverlap 4 149109156 244140625 = true := by decide +kernel
theorem overlap5 : verifyOverlap 5 2104158323 3515625000 = true := by decide +kernel
end WeaklyModularCurvature.Interaction
