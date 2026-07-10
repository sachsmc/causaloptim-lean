# causaloptim-lean

A [Lean 4](https://leanprover.github.io/) formalization of the main results of

> M. C. Sachs, G. Jonzon, A. Sjölander, E. E. Gabriel.
> *A General Method for Deriving Tight Symbolic Bounds on Causal Effects.*
> Journal of Computational and Graphical Statistics 32:2 (2023) 567–576.
> [doi:10.1080/10618600.2022.2071905](https://doi.org/10.1080/10618600.2022.2071905)

The paper underlies the [causaloptim](https://cran.r-project.org/package=causaloptim)
R package, which computes tight symbolic bounds on nonidentifiable causal queries
via vertex enumeration of a linear-programming dual.

## Correspondence between the paper and the Lean code

| Paper | Lean | File |
|---|---|---|
| DAG over categorical variables (topologically ordered) | `CausalOptim.CausalDAG` | `CausalOptim/SCM/Basic.lean` |
| NPSEM `w_i = F_{W_i}(pa_{W_i}, u_{W_i})` | `CausalOptim.SCM` | `CausalOptim/SCM/Basic.lean` |
| Recursive evaluation `g*` (existence/uniqueness) | `SCM.eval`, `SCM.eval_eq`, `SCM.eval_unique` | `CausalOptim/SCM/Basic.lean` |
| Response functions `f_W(·, r_W)`, variables `R_W` | `CausalOptim.RespFun` | `CausalOptim/SCM/ResponseFunction.lean` |
| **Proposition 1** (canonical partitions) | `SCM.proposition1`, `SCM.finite_canonicalPartition` | `CausalOptim/SCM/ResponseFunction.lean` |
| `\|ν(R_W)\| = c_W^{\|ν(Pa_W)\|}` | `RespFun.card`, `RespFun.card_respAssign` | `CausalOptim/SCM/ResponseFunction.lean` |
| Discretisation is faithful | `SCM.eval_eq_evalR` | `CausalOptim/SCM/ResponseFunction.lean` |
| **Proposition 2** (`p* = P*q`, `p = Pq`, `ΛP = P*`) | `LR.obs_spliceDist_eq_mulVec`, `LR.condObs_eq_mulVec`, `LR.lamMat_mul_pMat`, `LR.isUnit_lamMat` | `CausalOptim/LinearRelations.lean` |
| Prop. 2, "no other constraints" (completeness) | `LR.condObs_realizable` | `CausalOptim/LinearRelations.lean` |
| **Proposition 3** (atomic queries are `αᵀq`, binary `α`) | `Query.AtomicQuery.proposition3`, `Query.alphaR_mem_binary` | `CausalOptim/Queries.lean` |
| **Corollary 1** (linear combinations of atomic queries) | `Query.corollary1` | `CausalOptim/Queries.lean` |
| LP feasible set is compact | `Bound.isCompact_feasibleSet` | `CausalOptim/Bounds.lean` |
| **Proposition 4**, validity (and **Corollary 2**) | `Bound.proposition4_valid` | `CausalOptim/Bounds.lean` |
| **Proposition 4**, tightness | `Bound.proposition4_tight` | `CausalOptim/Bounds.lean` |
| Symbolic bounds via dual vertices (weak duality) | `Bound.dual_certificate_le_lowerBound`, `Bound.upperBound_le_dual_certificate` | `CausalOptim/Bounds.lean` |
| **Section 6.1** worked example (ternary `X → Y`, confounded): the LP optima equal the published closed-form bounds | `Example.lowerBound_eq`, `Example.upperBound_eq`, `Example.riskDifference_bounds` | `CausalOptim/Examples/ConfoundedTernary.lean` |

Formalization design notes:

* Variables are indexed by `Fin n` in topological order (parents have smaller
  index); this is without loss of generality and matches the paper's ordering
  of `𝓛`-side before `𝓡`-side variables.
* Structural functions take a parent assignment (`PaAssign`) as domain, so
  "`W_i` depends only on its parents and `U_{W_i}`" holds by construction.
* The paper's Conditions 3–4 (worst-case confounding within each side) are
  represented by *quantifying over all* joint distributions of the
  response-function variables of a side; the paper's "no non-redundant
  constraints" clause of Proposition 2 is formalized as surjectivity: every
  distribution `q` on the `𝓡`-side response functions is realized by a model
  compatible with the DAG.
* Proposition 4 is proved from first principles: validity from feasibility of
  compatible models, tightness from compactness of the feasible set (extreme
  value theorem) plus the realizability theorem — no LP duality is needed.
  The symbolic per-vertex bounds output by `causaloptim` are covered by the
  weak-duality certificate theorems: any dual-feasible `(y, z, u)` certifies
  a linear-in-`(p, d)` bound valid for every observed distribution, and by
  tightness the best certificate coincides with the exact bound.  Deriving
  the finite-max-over-vertices *form* of the bounds inside Lean (via
  strong duality plus vertex enumeration) is left as future work.

## Dependencies

* [Mathlib](https://github.com/leanprover-community/mathlib4) (pinned `v4.31.0`)
* [Verso](https://github.com/leanprover/verso) — renders the literate
  website; [doc-gen4](https://github.com/leanprover/doc-gen4) builds the API
  docs (dev mode only).
* [madvorak/duality](https://github.com/madvorak/duality) (formally verified
  strong duality for standard-form linear programs, arXiv:2409.08119) was
  used up to Lean `v4.18.0` but has no release for current toolchains; it
  will be re-added for the vertex-enumeration future work once one exists.
  No result currently depends on it.

## Building

```sh
lake exe cache get   # fetch Mathlib build cache
lake build           # builds all modules; CI enforces sorry-free
```

`CausalOptim/Test/Smoke.lean` prints the axioms of the main theorems; all
results depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Website

The modules are written as literate chapters and rendered with
[Verso](https://github.com/leanprover/verso); `./build-web.sh` assembles the
book together with the doc-gen4 API documentation into `_site/` (note that
the doc-gen4 step documents all of Mathlib and is very resource-hungry —
CI runs it via `.github/workflows/build_book.yml`, which deploys to GitHub
Pages on pushes to `main`).  To build just the book locally:

```sh
lake query :literateHtml   # prints the path of the generated site
```
