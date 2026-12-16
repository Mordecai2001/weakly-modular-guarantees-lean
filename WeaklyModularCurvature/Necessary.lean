import WeaklyModularCurvature.Trace
import WeaklyModularCurvature.Differences
import WeaklyModularCurvature.Table4
import WeaklyModularCurvature.Table5
namespace WeaklyModularCurvature.Interaction
open Finset Prefix Completion
set_option maxHeartbeats 1000000

/-- Exact unrestricted minimum of the disjoint count model, with
strict separation from all sums of lower-order interactions. -/
theorem separation4 :
    feasible 4 witness4 ∧ witness4 31 = value4 ∧
    ∀ f, feasible 4 f → value4 ≤ f 31 ∧ (f 31 ≤ value4 → ¬ lowerOrder 4 f) := by
  refine ⟨valid4,attained4,?_⟩
  intro f hf
  refine ⟨free4_bound f hf.2.1 hf.2.2,?_⟩
  intro he low
  exact (not_lt.mpr he) (restricted4_bound f hf.2.1 (add_differences hf low))

theorem no_overlap4 {V : Type} [DecidableEq V] {F : Finset V → ℝ}
    {Q : ℕ → Finset V} {O : Finset V} {h β : ℝ}
    (hf : Valid F (4/5) h (1/20) β) (path : Path F Q 1 (4+1))
    (size : O.card = 4+1) (norm : F O = 1)
    (upper : F (runA Q (4+1)) ≤ value4) : Disjoint (runA Q 4) O := by
  obtain ⟨p,len,cost,hit|dis⟩ := spend_of_run hf path size norm
  · have lower := overlap_bound overlap4 p len hit _ cost
    have lt : (244140625 : ℝ)*value4 < 149109156 := by norm_num [value4]
    norm_num at lower
    exfalso
    linarith only [lower,lt,upper]
  exact dis

/-- Exact unrestricted minimum of the disjoint count model, with
strict separation from all sums of lower-order interactions. -/
theorem separation5 :
    feasible 5 witness5 ∧ witness5 63 = value5 ∧
    ∀ f, feasible 5 f → value5 ≤ f 63 ∧ (f 63 ≤ value5 → ¬ lowerOrder 5 f) := by
  refine ⟨valid5,attained5,?_⟩
  intro f hf
  refine ⟨free5_bound f hf.2.1 hf.2.2,?_⟩
  intro he low
  exact (not_lt.mpr he) (restricted5_bound f hf.2.1 (add_differences hf low))

theorem no_overlap5 {V : Type} [DecidableEq V] {F : Finset V → ℝ}
    {Q : ℕ → Finset V} {O : Finset V} {h β : ℝ}
    (hf : Valid F (4/5) h (1/20) β) (path : Path F Q 1 (5+1))
    (size : O.card = 5+1) (norm : F O = 1)
    (upper : F (runA Q (5+1)) ≤ value5) : Disjoint (runA Q 5) O := by
  obtain ⟨p,len,cost,hit|dis⟩ := spend_of_run hf path size norm
  · have lower := overlap_bound overlap5 p len hit _ cost
    have lt : (3515625000 : ℝ)*value5 < 2104158323 := by norm_num [value5]
    norm_num at lower
    exfalso
    linarith only [lower,lt,upper]
  exact dis
end WeaklyModularCurvature.Interaction
