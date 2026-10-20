# Lean 4 formalization of *Unified Weakly Modular Function Guarantees*

![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0--rc4-3D3D3D)
![proofs](https://img.shields.io/badge/proofs-0_sorry-1CAC78)
![axioms](https://img.shields.io/badge/axioms-propext_%7C_Classical.choice_%7C_Quot.sound-1CAC78)

This project proves in Lean 4 with Mathlib every statement that the paper marks with
✓ Lean, together with the other results that Appendix C of the paper lists. The proofs
start from the definitions of the paper and from no other assumption. No proof uses
`sorry`, `admit` or `native_decide`, and the sources declare no `axiom`. Every result
depends only on the three standard axioms of Lean (`propext`, `Classical.choice` and
`Quot.sound`), and the build enforces this. `WeaklyModularCurvature/Axioms.lean` checks the
axiom report of 107 declarations with `#guard_msgs`, so `lake build` fails when any report
changes.

## Check it

The build needs [elan](https://github.com/leanprover/elan), which installs the Lean version
pinned in `lean-toolchain` (v4.35.0-rc4). Mathlib is pinned to a commit in
`lake-manifest.json`.

```bash
lake exe cache get          # download the compiled Mathlib
lake build                  # every proof and every axiom report
python scripts/verify.py    # the same build, then the digest of the sources
```

`python scripts/verify.py --kernel` also replays the whole environment in `leanchecker`.
That rechecks all of Mathlib and takes 30 minutes or more.

`verify.py` writes `verification/report.txt` and `verification/lean_verification.tex`. The
digest is the SHA-256 hash of `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`,
`WeaklyModularCurvature.lean` and `WeaklyModularCurvature/*.lean`, with line endings
normalized to LF. Appendix C of the paper prints its first 12 hexadecimal digits, so a match
confirms that these are the sources the paper describes. After adding a result, run
`python scripts/make_axiom_guard.py` to regenerate the guard file.

The CI workflow (`.github/workflows/lean_action_ci.yml`) does more than the local build. It
audits the axioms of every declaration in the namespace and replays the environment in two
kernels, the `leanchecker` of Lean and the independent `nanoda` checker.

## Paper statements and Lean declarations

All names are in the namespace `WeaklyModularCurvature`. Table 2 of the paper lists the
declarations behind each marked statement. The table below also covers the statements that
carry no marker.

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
| Lemma 1 (gap recursion) | `Steps` | `gap_recursion_gap` |
| Lemma 2 (averaging step) | `Steps` | `averaging_step` |
| Lemma 3 (batch step) | `TwoBounds` | `batch_step_run`, `batch_step` |
| Lemma 4 (curvature step) | `Steps` | `curvature_step` |
| Lemma 5 (superadditivity step) | `Steps` | `superadd_step` |
| [K1] to [K6] | `Known`, `Steps`, `Corollaries` | `known_nwf`, `known_cc` with `total_curvature_dr`, `known_dk`, `known_bian` with `recover_bian`, `known_bogunovic`, `known_sakaue` with `known_sakaue_submodular` and `recover_jmm` |
| Definition 5 (run inequalities (a) to (e)) | `SetFunction` | `RunSubmodRatio`, `RunSupermodRatio`, `RunCurvature`, `RunInvCurvature`, `RunSuperadd`, and the step from the whole function `runSubmodRatio_of`, `runSupermodRatio_of`, `runCurvature_of`, `runInvCurvature_of`, `runSuperadd_of` |
| Theorem 1, finite and exponential forms | `OneEta`, `SetFunction`, `TwoBounds` | `theorem1_one_eta`, `theorem1_one_eta_exp`, `theorem1_run`, `theorem1_run_Phi`, and for the whole function `theorem1`, `theorem1_exp`, `theorem1_Phi` |
| Theorem 2, finite and exponential forms | `OneEta`, `Corollaries`, `TwoBounds` | `theorem2_one_eta`, `theorem2_one_eta_Phi`, `theorem2_one_eta_run`, `theorem2_one_eta_run_Phi`, and with two ratios `theorem2_run`, `theorem2_run_Phi`, `theorem2`, `theorem2_Phi` |
| Corollary 3 | `OneEta`, `TwoBounds` | `four_parameter_one_eta`, `four_parameter_one_eta_exp`, `four_parameter_one_eta_run`, `four_parameter_one_eta_run_exp`, and with two ratios `four_parameter`, `four_parameter_exp`, `four_parameter_run`, `four_parameter_run_exp` |
| Theorems 1 and 2 for runs that choose no item of `O` (Section 4.4) | `TwoBounds` | `theorem1_no_overlap_run`, `theorem1_no_overlap`, `theorem2_no_overlap_run`, `theorem2_no_overlap` |
| Lemma 6 and Lemma B.1 (every run) | `SetFunction`, `OneEta`, `Corollaries` | `theorem1_run`, `theorem2_one_eta_run`, `theorem2_run` |
| Notation of Appendix B (credited gains, `Out` and `In`) | `SetFunction`, `TwoBounds` | `F_runA`, `Out_eq_of_disjoint`, `Kn_ge` |
| Lemma B.2 | `SetFunction`, `Theorem2` | `curv_accum_run`, `superadd_bound_run` |
| Lemma B.3 | `SetFunction`, `Theorem2` | `round_ineqs_run`, `round_ineq_aprime_run` |
| Lemma B.4 | `Cardinality`, `Glue` | `one_round`, `one_round_g` |
| Lemma B.5 | `Cardinality` | `phi_succ`, `phi_bounds`, `phi_key` |
| Lemma B.6 | `Cardinality`, `Glue` | `step_abstract`, `suffix_step`, `theorem1_scalar` |

The theorems whose names end in `_run` assume only the run inequalities of Definition 5. The
versions with the parameters of the whole function follow from them in one step each. The
declarations named `one_eta` state the results with the single ratio `η` of Definition 2,
and the two-ratio theorems underneath take its two restrictions as separate hypotheses.

## How the paper is modeled

`F` is a real function on the finite sets (`Finset`) of a type `V`. A run of batch greedy is
given by its batches `Q i`. Each batch has `q` items and avoids the earlier ones, and each of
its items has a round-start gain at least that of every item outside it. Greedy is the case
`(Q i).card = 1`. Rounds are indexed from `0`, so round `i` in Lean is round `i + 1` of the
paper, and `D 0` is the gap `D_1`. The ratio `η` of Definition 2 is the hypothesis
`hηall : SupermodRatioAll F η` in the `one_eta` theorems. The two-ratio theorems take its
restrictions as `hηrat` (sets of at most `q` items, `η_{V,q}`) and `hηempty` (at `S = ∅`,
`η_{∅,|V|}`). The total curvature of [K2] is the hypothesis `(1-α) ρ_j(∅) ≤ ρ_j(V \ {j})`
for every `j`. The credited gains of Appendix B list the items of `O` in each batch first.
In the formal statements `O` may be any set of `k` items, since the proofs never use its
optimality.

`Sanity.lean` applies every theorem, lemma and known result to concrete instances and
discharges all hypotheses, so no statement holds only because its hypotheses contradict each
other. The function there is `F(S) = |S|`. The runs are greedy with one item per round on
`ℕ` (it never picks an item of its comparison set, so the no-overlap theorems apply), a
single round of three items, and greedy on the ground set `Bool` for [K2]. The `_run`
theorems are applied there too, with the run inequalities derived from those of the whole
function.

## Labels in the source comments

The comments in the `.lean` files follow the numbering of a longer version of the paper.
They translate as follows.

| Comments | Paper |
|---|---|
| Section 1 | Section 2 |
| Section 2, [D2] | Section 2.1 and Algorithm 1 |
| Section 3 | Section 2.2 |
| Section 4 | Section 3 and Appendix A |
| Section 5 | Section 4 |
| Appendix A | Section 4.4 and Appendix B |
| [D1] | the setting of Section 2 |
| [D3], [D4], [D5], [D6] | Definitions 1, 2, 3 and 4 |
| [D7] | Definition 5 |
| [P1] | `γ ≥ 1 - β` in Section 2.2 |
| [B1] | the superadditivity ratio `η_{∅,\|V\|}` of Section 2.2 |
| [G2], [G3] | Eq. (1) |
| Lemmas 1, 2, 3, 4, 5 | Lemmas 1, 4, 2, 3, 5 |
| Lemma A.1 | Lemma 6 and Lemma B.1 |
| Lemmas A.2 to A.6 | Lemmas B.2 to B.6 |
| Examples 1, 2, 3 | `F_1`, `F_2` and the three-item function of Section 2 |
| [N1], [N3] | the notation of Appendix B |
| F1 to F3, [F6] | elementary facts used in the proofs (F2 and F3 restate Mathlib theorems) |
| Theorems 1 and 2, Corollary 3, [K1] to [K6] | the same numbers |

## What is not checked

- The known results [K1] to [K6] are proved as special cases of Theorem 1 and its
  exponential form, not by repeating the original proofs.
- Algorithm 1 itself is not executed. Lean takes a run as given by its batches, with the
  property that defines the greedy choice.
- The full kernel replays (`leanchecker` and `nanoda`) run in CI. A local `leanchecker`
  replay rechecks all of Mathlib and is slow.
