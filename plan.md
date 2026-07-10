# causaloptim-lean — project status

*Last updated: 2026-07-10 (M6 landed)*

## Overview

A Lean 4 formalization of the main results of

> M. C. Sachs, G. Jonzon, A. Sjölander, E. E. Gabriel.
> *A General Method for Deriving Tight Symbolic Bounds on Causal Effects.*
> JCGS 32:2 (2023) 567–576.

the paper underlying the [causaloptim](https://cran.r-project.org/package=causaloptim)
R package, which computes tight symbolic bounds on nonidentifiable causal
queries via vertex enumeration of a linear-programming dual. Dependencies:
Mathlib (pinned `v4.18.0`) and madvorak/duality `v3.5.0`.

## Completed (committed, sorry-free)

All main results of the paper are formalized across four commits
(milestones M0–M5). Every theorem is sorry-free and depends only on the
standard axioms `propext`, `Classical.choice`, `Quot.sound` (checked by
`CausalOptim/Test/Smoke.lean`); CI (`.github/workflows/ci.yml`) builds on
every push/PR.

| Milestone | Result | Lean | File | Commit |
|---|---|---|---|---|
| M0+M1 | Project infrastructure; DAG + NPSEM (SCM) core; recursive evaluation `g*` | `CausalDAG`, `SCM`, `SCM.eval`, `SCM.eval_unique` | `CausalOptim/SCM/Basic.lean` | `e6de4ca` |
| M0+M1 | **Proposition 1** — canonical partitions / response functions; faithfulness of the discretisation; cardinality `\|ν(R_W)\| = c_W^{\|ν(Pa_W)\|}` | `SCM.proposition1`, `SCM.finite_canonicalPartition`, `SCM.eval_eq_evalR`, `RespFun.card` | `CausalOptim/SCM/ResponseFunction.lean` | `e6de4ca` |
| M2 | **Proposition 2** — linear relations `p* = P*q`, `p = Pq`, `ΛP = P*`; completeness ("no other constraints") as realizability of every `q` | `LR.obs_spliceDist_eq_mulVec`, `LR.condObs_eq_mulVec`, `LR.lamMat_mul_pMat`, `LR.isUnit_lamMat`, `LR.condObs_realizable` | `CausalOptim/LinearRelations.lean` | `df752fa` |
| M3 | **Proposition 3** + **Corollary 1** — atomic queries are `αᵀq` with binary `α`; linear combinations thereof | `Query.AtomicQuery.proposition3`, `Query.alphaR_mem_binary`, `Query.corollary1` | `CausalOptim/Queries.lean` | `36dd4b8` |
| M4+M5 | **Proposition 4** + **Corollary 2** — validity and tightness of the LP bounds; compactness of the feasible set; weak-duality symbolic-bound certificates | `Bound.proposition4_valid`, `Bound.proposition4_tight`, `Bound.isCompact_feasibleSet`, `Bound.dual_certificate_le_lowerBound`, `Bound.upperBound_le_dual_certificate` | `CausalOptim/Bounds.lean` | `45a55b6` |

Design notes (full details in `README.md`): variables are `Fin n`-indexed in
topological order; worst-case confounding is expressed by quantifying over all
joint distributions of a side's response-function variables; Proposition 4 is
proved from first principles (extreme value theorem + realizability), with the
per-vertex symbolic bounds of `causaloptim` covered by the weak-duality
certificate theorems.

## M6 — Section 6.1 worked example (complete)

`CausalOptim/Examples/ConfoundedTernary.lean` (0 sorries) — the paper's
**Section 6.1 worked example**: ternary exposure `X`, binary outcome `Y`,
`X → Y`, all-confounded (empty `𝓛`-side, 24-parameter `q`). It proves:

- `lowerBound_eq` / `upperBound_eq` — the LP optima of Proposition 4 equal the
  published closed-form risk-difference bounds
  `p{X=x₁,Y=1} + p{X=x₂,Y=0} − 1` and `1 − p{X=x₁,Y=0} − p{X=x₂,Y=1}`,
  for every observed `p` and every pair `x₁ ≠ x₂` (weak-duality certificates
  for the `≥`/`≤` halves, an explicit feasible `qLow` for attainment).
- `prob_Qy` — Proposition 3 instantiated on the queries `p{Y(X=a)=1}`.
- `riskDifference_bounds` — the paper-facing statement: in any compatible
  causal model the risk difference lies between the two expressions.

Landed: the file compiles at default heartbeats (an instance-mismatch defeq
explosion when applying `proposition3` was fixed by rebuilding the
`stdSimplex` membership via `Fintype.sum_subsingleton`), is imported from
`CausalOptim.lean` (CI covers it), its three main theorems are in
`Test/Smoke.lean`'s axiom checks (all depend only on `propext`,
`Classical.choice`, `Quot.sound`), and it is in the README table.

## Future work

- Derive the finite-max-over-vertices *form* of the symbolic bounds inside
  Lean, via madvorak/duality's strong duality plus vertex enumeration
  (explicitly deferred in the README).
- Further worked examples from Section 6 of the paper (e.g. instrumental
  variables / Balke–Pearl-style bounds).
