# Lean 4 formalization of *Unified Weakly Modular Function Guarantees*

![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0--rc4-3D3D3D)
![proofs](https://img.shields.io/badge/proofs-0_sorry-1CAC78)
![axioms](https://img.shields.io/badge/axioms-propext_%7C_Classical.choice_%7C_Quot.sound-1CAC78)

This project formalizes the results marked ✓ Lean in the paper and its appendix.
Proposition D.1 gives a randomized query lower bound for each global parameter.
Each theorem states its hypotheses explicitly. No proof uses
`sorry`, `admit` or `native_decide`, and the sources declare no `axiom`. Every result
depends only on the three standard axioms of Lean (`propext`, `Classical.choice` and
`Quot.sound`), and the build enforces this. `WeaklyModularCurvature/Axioms.lean` checks the
axiom report of 744 declarations with `#guard_msgs`, so `lake build` fails when any report
changes.

## Value queries and greedy separation

[Oracle.lean](WeaklyModularCurvature/Oracle.lean) proves Proposition D.1 for any one of the four best global parameters.
For a fixed random tape, the algorithm records a finite set of distinct queries.
Its answer must be unchanged on any oracle agreeing there. This includes adaptive
algorithms. Oracle.randomized assumes success probability at least 2/3 on every
normalized monotone input, with strict absolute error below 1/10. The expectation
is over the algorithm's randomness on the cardinality function alone. The proof
assumes integrable success indicators and distinct-query count. Oracle.run_cost
also bounds the exact deterministic decision tests for three run parameters.

[Blocks.lean](WeaklyModularCurvature/Blocks.lean) models Example 1 by its coverage count. It verifies the first choice,
the optimum, parameters, values on all final sets containing that choice, both
limits and the two eight-item budget comparisons.

[Ratio.lean](WeaklyModularCurvature/Ratio.lean) proves the recorded-gain tests, the empty-base reduction and the
leave-one-out curvature test. With positive singleton weights after discarding
zero-weight items, Ratio.compute gives an exact sequence of at most n + 1
minimizations. Ratio.nested proves strict descent of the selected sets while
the minimum remains negative. Ratio.cut proves the cost identity for feasible
cuts of the coverage network. [Spectral.lean](WeaklyModularCurvature/Spectral.lean) restricts the normalized matrix
upper bound to each principal submatrix and proves the inverse-trace inequality.
The implementation of a submodular minimization oracle, flow solver or eigensolver
and the application-specific numerical code are outside these proofs.

## Exact worst case for three run parameters

[RunExact.lean](WeaklyModularCurvature/RunExact.lean) constructs an instance on exactly
2k items for every feasible triple, with q ≥ 2, k = ql, 0 < γ ≤ 1, and
1 − α + α/q ≤ η ≤ 1 for 0 ≤ α ≤ 1. The theorem uses c = 1 − α. It proves
optimality, the greedy comparisons, every prefix value and that the three run
constants are best possible. The batch ratio is required on the selected batches.
The construction allows a lower global supermodularity ratio.

## Finite joint guarantee

[First.lean](WeaklyModularCurvature/First.lean) proves the guarantee for arbitrary
overlaps. Write x = γη, h = x/l, a = 1 − (1 − α)/η. Start with y₀ = 0 and y₁ = h.
For 1 ≤ i < l use

    yᵢ₊₁ = yᵢ + h max(1 − a yᵢ, x − β l (yᵢ − h)/(l − 1)).

The first batch receives its full singleton credit. The one-round case uses y₁ alone.
The proof compares this recursion to the baseline in [Joint.lean](WeaklyModularCurvature/Joint.lean).
At (α, β, γ, η) = (4/5, 1/5, 8/9, 9/10) with four rounds the new value is exactly
838883/1265625, compared with 10212/15625 before the correction.

[Clipped.lean](WeaklyModularCurvature/Clipped.lean) proves attainment for every
positive number of rounds and q ≥ 2, with k = ql, η ≥ 1 − α + α/q and
γ ≥ k(1 − β)/(k − β), if either β = 0 or (1 − ah)^(l−1) ≥ η.
The existential theorem proves the inequalities for the specified constants,
optimality, greedy eligibility and every prefix value. The special case
[JointTight.lean](WeaklyModularCurvature/JointTight.lean) additionally witnesses
sharp curvature and ratio for α = γ = 1, β = 0, 1/q ≤ η < 1.

The separate finite bounds remain in [Credit.lean](WeaklyModularCurvature/Credit.lean).
The previous version of the joint result is available at commit 0359948.


## Propositions 5–7

- In Appendix E.6, Prefix.minimum_iff equates the two labeled minimum problems
  in both directions, including attainment. The ambient set has at least 3k
  labels so the suffix can use fresh blocks. Prefix.price_at_minimum proves
  the price restriction and Prefix.fixed_pattern gives the two-item exception
  for a prescribed overlap.
- In Appendix E.7, Triples.geometric_lower gives the lower bound and
  Triples.uniform_minimum constructs a finite optimal instance. This includes
  the interpolation of all three rectangles, the singleton case with its
  extra hypothesis, the sampling distribution and all lengths. The variable
  c denotes 1 − α. Triples.sharp_endpoint rules out a larger uniform η endpoint.
- In Appendix E.8, Interaction.optimum4 and Interaction.optimum5 give the lower
  bounds for five and six rounds and characterize the permutation average at
  equality. Interaction.minimum4 and Interaction.minimum5 give matching
  witnesses with optimal comparators. Table4 and Table5 check the complete
  primal data and the weighted inequalities using kernel reduction.

The formal proofs use the finite geometric sum. The general determinant formula,
the continuous comparison, switching formulas and experiments are outside Lean.

## Check it

The build needs [elan](https://github.com/leanprover/elan), which installs the Lean version
pinned in `lean-toolchain` (v4.35.0-rc4). Mathlib is pinned to a commit in
`lake-manifest.json`.

```bash
lake exe cache get          # download the compiled Mathlib
lake build                  # every proof and every axiom report
python scripts/verify.py --project-kernel --kernel  # replay project and full environment
```

With both flags the two replays run concurrently. The full replay rechecks all
of Mathlib and can take over 30 minutes. Omit `--kernel` for the project-only check.
Running the script replaces the local report with the checks requested on that run.

`verify.py` writes `verification/report.txt` and `verification/lean_verification.tex`. The
digest is the SHA-256 hash of `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`,
`WeaklyModularCurvature.lean` and `WeaklyModularCurvature/*.lean`, with line endings
normalized to LF. Appendix C of the paper prints its first 12 hexadecimal digits, so a match
confirms that these are the sources the paper describes. After adding a result, run
`python scripts/make_axiom_guard.py` to regenerate the guard file.

The CI workflow (`.github/workflows/lean_action_ci.yml`) does more than the local build. It
audits the axioms of every declaration in the namespace and replays the environment in the
kernel of Lean with `leanchecker`.

The project also passes [nanoda](https://github.com/ammkrn/nanoda_lib), a type checker for Lean
written independently of the Lean kernel. `scripts/nanoda_check.sh` exports every declaration
of the namespace together with every declaration it depends on, down to the definitions of
Lean itself, and checks the export in nanoda. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted, and any other axiom in the export is an error. The same export is then replayed from an empty environment
with `leanchecker --from-export`. This covers the transitive dependencies of the exported
declarations. The `--kernel` run above additionally checks the rest of Mathlib.

For source digest `6e2013826a41`, both the project and full replays passed.
The [verification report](verification/report.txt) records the complete hash.
The export contains 1,875
project declarations and their dependencies. Nanoda checked 59,395 declarations with
zero type-checking errors. Its pretty printer reported “Unable to print axioms”.
Lean accepted the export on two machines. The script pins nanoda at `9d6964f` and
lean4export at `df81913`. It needs Git and Cargo.

```bash
bash scripts/nanoda_check.sh
```

## Paper statements and Lean declarations

All names are in the namespace `WeaklyModularCurvature`. Table 5 of the paper lists the
declarations behind each marked statement. The table below also covers the statements that
carry no marker. Some older modules retain the numbering of the earlier manuscript.

| Paper | Lean file | Declarations |
|---|---|---|
| Setting of Section 2: monotone `F` with `F(∅) = 0`, gains, Eq. (1), submodularity | `Classes`, `SetFunction`, `Steps` | `NormalizedMonotone`, `gain`, `gain_nonneg`, `chain_rule`, `telescoping`, `submod_set_iff_DR`, `submodRatio_of_DR` |
| Algorithm 1 (a run of batch greedy) | `SetFunction` | `runA` |
| Definition 1 (submodularity ratio `γ`) | `Classes` | `SubmodRatio`, `submodRatio_of_all` |
| Definition 2 (supermodularity ratio `η`) and its restrictions `η_{V,q}` and `η_{∅,\|V\|}` | `OneEta`, `Classes`, `Corollaries` | `SupermodRatioAll`, `supermod_global_restrict`, `SupermodRatio`, `SuperaddRatio`, `eta_one_of_q1` |
| Definition 3 (generalized curvature `α`) | `Classes` | `WeaklyDRSupermodular`, `generalized_curvature_iff` |
| Definition 4 (inverse generalized curvature `β`) | `Classes` | `WeaklyDRSubmodular`, `inverse_curvature_iff` |
| `γ ≥ 1 - β` (Section 2.2) | `Corollaries`, `Theorem2` | `gamma_of_beta`, `set_inv_curv_gen` |
| The two-item functions `F_1` and `F_2` of Section 2 | `Examples` | `Examples.complementary_pair`, `Examples.redundant_pair`, `Examples.redundant_superadd`, `Examples.redundant_total_curvature` |
| The three-item function of Section 2 (`η = 1` and `α = 0` give no guarantee) | `Known` | `trapF`, `trap_greedy`, `trap_batch`, `trap_parameters` |
| Lemma 1 (gap recursion) | `CreditScalar` | `gap_recursion_credit` |
| Lemma 2 (averaging step) | `Steps` | `averaging_step` |
| Lemma 3 (batch step) | `TwoBounds` | `batch_step_run`, `batch_step` |
| Lemma 4 (curvature step) | `Credit` | `curvature_step_credit_disjoint_run` |
| Lemma 5 (superadditivity step) | `Credit` | `superadd_step_credit_run` |
| [K1] to [K6] | `Known`, `Steps`, `Corollaries` | `known_nwf`, `known_cc` with `total_curvature_dr`, `known_dk`, `known_bian` with `recover_bian`, `known_bogunovic`, `known_sakaue` with `known_sakaue_submodular` and `recover_jmm` |
| Definition 5 | `Credit`, `SetFunction` | `RunSubmodRatio`, `RunSupermodRatio`, `RunCurvStart`, `RunInvCurvStart`, `RunSuperadd` |
| Theorem 1 | `Credit` | `theorem1_credit`, `theorem1_credit_Phi`, `theorem1_credit_run`, `theorem1_credit_run_Phi` |
| Theorem 2 | `Credit` | `theorem2_credit`, `theorem2_credit_Phi`, `theorem2_credit_run`, `theorem2_credit_run_Phi` |
| Theorem 3 and finite comparisons | `First`, Joint | first_bound, first_bound_run, first_dominates, first_strict, first_example, joint_bound_ge_credit, jointY_ge_max_Phi |
| Batch ratio floor | `Credit` | `supermod_floor_run`, `theorem1_credit_max` |
| Example 1 | Blocks | Blocks.sharp, Blocks.limits, Blocks.comparisons |
| Proposition D.1 | Oracle | Oracle.randomized, Oracle.deterministic, Oracle.hidden_bounds |
| Appendix D.3 | Oracle | Oracle.same_run, Oracle.run_cost |
| Appendix D.3 | Ratio | Ratio.recorded, Ratio.common, Ratio.curvature, Ratio.subproblem, Ratio.nested, Ratio.compute, Ratio.cut |
| Appendix D.3 | Spectral | Spectral.restrict_upper, Spectral.ratio |
| Proposition 2 | RunExact, Credit | RunExact.attained, RunExact.best_constants, supermod_floor_run, theorem1_credit_run |
| Proposition 3 and Appendix E.4 | Clipped, JointTight | Clipped.clipped_attained, joint_attained |
| Lemma 6 and Appendix B | Credit, CreditScalar, Joint, First | `gap_bound_credit_run`, `curvature_step_credit_run`, `superadd_step_credit_run`, `round_ineqs_credit_run`, `one_round_credit`, `suffix_credit`, `joint_step`, `first_bound_run` |
| Appendix E.5 | First, Sharp, Orbit | first_facts, baseline_cut, inverse_floor, pair_backward, sharp_cuts, interior_infeasible, Orbit.counts_iff, Orbit.equal_counts_perm, Completion.extend, completion_optimal |
| Proposition 5, Appendix E.6 | PrefixMinimum, Bounds, Pattern | Prefix.minimum_iff, Prefix.price_at_minimum, Prefix.fixed_pattern |
| Proposition 6, Appendix E.7 | Value, UniformRegion, Endpoint | Triples.geometric_lower, Triples.uniform_minimum, Triples.sharp_endpoint |
| Proposition 7, Appendix E.8 | ExactOrders | Interaction.optimum4, Interaction.minimum4, Interaction.optimum5, Interaction.minimum5 |

The run versions require the parameter inequalities only at the bases used by the proof.
For Theorem 1 the batch ratio suffices. Theorems 2 and 3 use a common ratio for the
batch and empty-base inequalities. Theorem 3 dominates both separate bounds when the
parameters match. Some runs admit a stronger batch ratio for Theorem 1.

## How the paper is modeled

`F` is a real function on the finite sets (`Finset`) of a type `V`. A run of batch greedy is
given by its batches `Q i`. Each batch has `q` items and avoids the earlier ones, and each of
its items has a round-start gain at least that of every item outside it. Greedy is the case
`(Q i).card = 1`. Rounds are indexed from `0`, so round `i` in Lean is round `i + 1` of the
paper, and `D 0` is the gap `D_1`. The ratio `η` of Definition 2 is the hypothesis
`hηall : SupermodRatioAll F η` in the `one_eta` theorems. The two-ratio theorems take its
restrictions as `hηrat` (sets of at most `q` items, `η_{V,q}`) and `hηempty` (at `S = ∅`,
`η_{∅,|V|}`). The total curvature of [K2] is the hypothesis `(1-α) ρ_j(∅) ≤ ρ_j(V \ {j})`
for every `j`. The lower bounds compare the run to any set of k items.
The attaining example additionally proves that its comparison set is optimal.

## Scope

The proofs cover the finite bounds, the constructions for Propositions 2 and 3 and the
equality conditions used in the sharpness test. The orbit theorem assumes
invariance of the linear system and transitivity on each count class.
The extension lemma assumes a lifted feasible prefix with unused final labels.
Lean also checks the equal-count permutation lemma and the arithmetic contradiction
for the three-round example. The solver and determinant formula remain outside Lean.

CI runs the build, axiom audit and project replay. Run the independent checker
separately with the command above.
