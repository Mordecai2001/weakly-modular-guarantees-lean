import WeaklyModularCurvature.Joint

/-! # Elimination of the terminal batch
Index suffixes backwards. Index zero is the single projected final payment.
Prices and costs are in units of q times the batch ratio. -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Prefix

/-- Excess of remaining comparator items above the threshold comes entirely
from comparator items selected now. This includes partial overlap. -/
theorem excess {V : Type} [DecidableEq V] (O Q : Finset V) (f : V → ℝ)
    (m a : ℝ) (selected : ∀ i ∈ Q, m ≤ f i)
    (outside : ∀ i ∈ O, i ∉ Q → f i ≤ m)
    (paid : ∑ i ∈ Q, f i ≤ Q.card * a) :
    ∑ i ∈ O, f i - (O.card:ℝ)*m ≤ (Q.card:ℝ)*(a-m) := by
  have e : ∑ i ∈ O, (f i - m) ≤ ∑ i ∈ Q, (f i - m) := by
    calc
      _ ≤ ∑ i ∈ O ∩ Q, (f i - m) := by
        apply sum_le_sum_of_subset_of_nonpos inter_subset_left
        intro i hi hn
        exact sub_nonpos.mpr (outside i hi (fun h => hn (mem_inter.mpr ⟨hi,h⟩)))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun i h _ => sub_nonneg.mpr (selected i h))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  linarith

theorem mean_le (K q n a m u : ℝ) (hq : 0 < q) (hK : n*q ≤ K)
    (he : K*(u-m) ≤ q*(a-m)) (ha : m ≤ a) (hn : 0 ≤ n) :
    n*u ≤ a+(n-1)*m := by
  rcases le_total u m with h|h
  · nlinarith
  apply le_of_mul_le_mul_left _ hq
  linarith [mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr h)]

structure Prices (N : ℕ) where
  paid : ℕ → ℝ
  low : ℕ → ℝ
  mean : ℕ → ℝ
  total : ℕ → ℝ
  terminal : total 0 = mean 0
  add : ∀ i < N, total (i+1) = paid i + total i
  covers : ∀ i < N, low i ≤ paid i
  avg : ∀ i < N, ((i:ℝ)+2)*mean (i+1) ≤ paid i + ((i:ℝ)+1)*low i

variable {N : ℕ} (P : Prices N)

def legal (j n : ℕ) : Prop := ∀ i, j ≤ i → i < n → P.mean j ≤ P.low i
def saving (j : ℕ) := P.total j - ((j:ℝ)+1)*P.mean j

/-- Either the terminal price is legal or an earlier legal cut strictly
reduces cost. The extra bound on the replacement price allows induction. -/
theorem repair (n : ℕ) (hn : n ≤ N) :
    ∃ j ≤ n, legal P j n ∧ ((n:ℝ)+1)*P.mean j ≤ P.total n ∧
      (j = 0 ∨ 0 < saving P j) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by intro i _ h; omega,by simp [P.terminal],Or.inl rfl⟩
  | succ n ih =>
    have lt : n < N := hn
    have add := P.add n lt
    by_cases bad : ((n:ℝ)+1)*P.low n < P.total n
    · have h : (((n+1:ℕ):ℝ)+1)*P.mean (n+1) < P.total (n+1) := by
        push_cast
        linarith [P.avg n lt]
      exact ⟨n+1,le_rfl,by intro i _ hi; omega,h.le,Or.inr (sub_pos.mpr h)⟩
    obtain ⟨j,hj,hleg,hprice,hs⟩ := ih (by omega)
    have le : P.mean j ≤ P.low n :=
      le_of_mul_le_mul_left (hprice.trans (not_lt.mp bad)) (by positivity)
    refine ⟨j, by omega, ?_, ?_, hs⟩
    · intro i hji hi
      by_cases e : i = n
      · simpa [e] using le
      exact hleg i hji (by omega)
    · push_cast
      linarith [P.covers n lt]

/-- Abstract only the count-table lift at a legal price. The minimum over
all projections equals the full value, and *every* minimizer extends at zero. -/
theorem exact_projection {I : Type} (tables : I → Prices N) (V : ℝ)
    (best : I) (attain : (tables best).total N ≤ V)
    (complete : ∀ t j, j ≤ N → legal (tables t) j N →
      V ≤ (tables t).total N - saving (tables t) j) :
    (∀ t, V ≤ (tables t).total N) ∧ (tables best).total N = V ∧
    ∀ t, (tables t).total N ≤ V → legal (tables t) 0 N := by
  have all : ∀ t, V ≤ (tables t).total N ∧
      ((tables t).total N ≤ V → legal (tables t) 0 N) := by
    intro t
    obtain ⟨j,hj,hleg,_,hs⟩ := repair (tables t) N le_rfl
    have bound := complete t j hj hleg
    rcases hs with rfl|hs
    · simp [saving,(tables t).terminal] at bound
      exact ⟨bound,fun _ => hleg⟩
    · exact ⟨by linarith,fun h => by exfalso; linarith⟩
  exact ⟨fun t => (all t).1,le_antisymm attain (all best).1,fun t => (all t).2⟩

end WeaklyModularCurvature.Prefix
