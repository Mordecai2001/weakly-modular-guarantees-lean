# Lean 4 formalization of *Unified Weakly Modular Function Guarantees*

![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0--rc4-3D3D3D)
![proofs](https://img.shields.io/badge/proofs-0_sorry-1CAC78)
![axioms](https://img.shields.io/badge/axioms-propext_%7C_Classical.choice_%7C_Quot.sound-1CAC78)

The library formalizes the statements marked Lean in the manuscript.
The guard file checks every retained theorem and lemma. The only allowed
axioms are propositional extensionality, classical choice and quotient soundness.

## Proof scope

The 36 entry points in the paper's declaration table cover eleven results.
The library contains their transitive proof dependencies. The audit in
`scripts/check_scope.py` reads the compiled declarations, follows references in
both types and proof terms, and checks that every explicit source declaration
is reachable. It also checks that each theorem and lemma has an axiom guard.
Lean creates additional declarations for structures, recursion and rewriting.

| Paper | Main Lean modules | What is checked |
|---|---|---|
| Theorems 1 and 2 | Credit, CreditScalar | Finite and exponential guarantees, including runs that overlap an optimum |
| Theorem 3 | First, Joint | Full first-round credit and the comparisons with the two separate guarantees |
| Theorem 5 | Schedule | The worst case from the two curvatures for every schedule of batch sizes, an attaining function and run, equal batches and the best schedule |
| Example 1 | Blocks | Coverage parameters, first choice, optimum, finite comparisons and both limits |
| Proposition 2 | RunExact, Credit | The batch ratio floor and attainment for every feasible triple of run parameters |
| Proposition 3 | Clipped | Attainment of the joint bound at every prefix under its hypotheses |
| Proposition D.1 | Oracle | Randomized and deterministic lower bounds for each best global parameter |
| Proposition 5 | PrefixMinimum, Bounds, Pattern | Equivalent labeled minimum problems, price restriction and fixed-pattern exception |
| Proposition 6 | Value, UniformRegion, Endpoint | Geometric lower bound, attaining construction and sharp endpoint |
| Proposition 7 | ExactOrders | Matching values for five and six rounds and the interaction obstruction at equality |

Theorem 5 has two parts. `schedule_bound` holds for every monotone set function with
the two curvature inequalities, every run with batch sizes at least one that sum to k,
and every rule for breaking ties. `schedule_attained` gives, for all curvatures and
batch sizes, a function and a run whose value equals the bound.

For Proposition D.1 the query set and answer are functions of a random tape and
a value oracle. If another oracle agrees on the queried sets, the output on the
same tape must agree. This allows adaptive queries. The expected cost counts
distinct queries on the cardinality function. The error is strictly below 1/10
with probability at least 2/3 on every normalized monotone input.

Proposition 5 assumes at least 3k labels to allow a reserve of zero-gain items.
The proof of Proposition 6 includes all three interpolation rectangles and the
extra singleton hypothesis. The exact arithmetic in Proposition 7 uses the
complete primal data and weighted inequalities. The unmarked examples, parameter
computation algorithms, separate-ratio bounds in Appendix B.7, continuous
switching and determinant formulas and
experimental code are outside this library.

## Verification record

The [verification report](verification/report.txt) identifies the checked sources
by SHA-256 prefix <code>b0152b1fff0a</code>. All 620 axiom guards passed. The project
and full kernel replays passed, including Mathlib in the full replay. Two machines
independently accepted the same export from an empty Lean environment. The export
included 1,473 project declarations. Nanoda checked 46,038 declarations including
dependencies with no typechecking errors.

## Reproduction

Run from the Lean project directory with the toolchain pinned in `lean-toolchain`.

```bash
lake exe cache get
lake build
python scripts/check_scope.py
python scripts/verify.py --project-kernel --kernel
```

The replays run concurrently, the project replay ten modules at a time to limit its
memory. The full replay includes Mathlib and can take over 30 minutes. The script writes `verification/report.txt` and
`verification/lean_verification.tex`. The digest covers both Lake files,
the toolchain, the root module and the library sources, with LF line endings.
The independent export check uses `bash scripts/nanoda_check.sh` and requires
Git, Cargo and network access.

## Maintaining the library

Update the entry points in `scripts/check_scope.py` when changing the declaration
table. Update the name list in `scripts/make_axiom_guard.py` for any new or removed
lemmas. Regenerate the guard file after building the proof modules, then run all
checks above. The CI build audits the namespace, replays the environment and checks
reachability. The separate nanoda check runs on the exported declarations and their
dependencies.
