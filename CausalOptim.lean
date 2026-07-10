/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael C. Sachs, Claude
-/
import CausalOptim.Probability.Finite
import CausalOptim.SCM.Basic
import CausalOptim.SCM.ResponseFunction
import CausalOptim.LinearRelations
import CausalOptim.Queries
import CausalOptim.Bounds
import CausalOptim.Examples.ConfoundedTernary

/-!
# Tight Symbolic Bounds on Causal Effects

This is a Lean 4 formalization of the main results of

> M. C. Sachs, G. Jonzon, A. Sjölander, E. E. Gabriel,
> *A General Method for Deriving Tight Symbolic Bounds on Causal Effects*,
> Journal of Computational and Graphical Statistics 32:2 (2023) 567–576.
> [doi:10.1080/10618600.2022.2071905](https://doi.org/10.1080/10618600.2022.2071905)

The paper underlies the
[causaloptim](https://cran.r-project.org/package=causaloptim) R package,
which computes *tight symbolic bounds* on causal queries that cannot be
identified from observational data alone.

## The problem

Suppose we observe the joint distribution of some categorical variables, and
we want to know the effect of intervening on one of them — say, the risk
difference `p{Y(X = 1) = 1} − p{Y(X = 0) = 1}`.  When `X` and `Y` are
confounded by variables we cannot measure, no amount of data pins this
quantity down: it is *nonidentifiable*.  But the data are not silent either —
they constrain the effect to an interval.  The paper gives a general,
automatable method for computing the exact endpoints of that interval as
*symbolic expressions* in the observed probabilities, for any causal DAG
in a large class and any causal query of a general form.

The method proceeds in four steps, each formalized in a chapter of this
development:

1. Replace each unobserved structural function by a finite *response
   function* variable, reducing an arbitrary structural causal model to a
   canonical discrete one (**Proposition 1**).
2. Show the observed distribution `p` is a *linear* function `p = P q` of
   the joint distribution `q` of the response-function variables, and that
   nothing else about `q` is knowable (**Proposition 2**).
3. Show the causal query of interest is also linear in `q`:
   an atomic query has the form `αᵀ q` with binary coefficients
   (**Proposition 3**), and general queries are linear combinations
   (**Corollary 1**).
4. Optimize `αᵀ q` over all `q` compatible with the observations — a linear
   program.  Its optimum is a valid and *tight* bound on the causal query
   (**Proposition 4**, **Corollary 2**), and the vertices of the dual
   feasible region yield the closed-form symbolic bounds that `causaloptim`
   outputs.

## How to read this development

Each chapter is a Lean module rendered with its surrounding prose; the code
you see is the code that is checked.  The chapters build on one another in
order:

1. **Finite probability preliminaries** (`CausalOptim.Probability.Finite`):
   probability mass functions on finite types as elements of the standard
   simplex, marginals, and pushforwards.
2. **Causal DAGs and structural causal models** (`CausalOptim.SCM.Basic`):
   DAGs over categorical variables, nonparametric structural equation
   models, and the recursive evaluation map `g*`.
3. **Response functions — Proposition 1**
   (`CausalOptim.SCM.ResponseFunction`): the canonical partition of the
   latent space, the response-function variables `R_W`, and the proof that
   the discretisation is faithful.
4. **Linear relations — Proposition 2** (`CausalOptim.LinearRelations`):
   the matrix `P` with `p = P q`, the conditional version `ΛP = P*`, and
   completeness — every `q` is realized by some compatible model.
5. **Causal queries are linear — Proposition 3** (`CausalOptim.Queries`):
   path-dependent interventions, potential outcomes as functional
   expressions, and `Q = αᵀ q` with `α ∈ {0,1}^{ℵ_𝓡}`.
6. **Tight bounds via linear programming — Proposition 4**
   (`CausalOptim.Bounds`): the feasible set, compactness, validity and
   tightness of the LP optima, and weak-duality certificates for the
   symbolic per-vertex bounds.
7. **Worked example** (`CausalOptim.Examples.ConfoundedTernary`): the
   paper's Section 6.1 — a confounded ternary exposure and binary outcome —
   where the LP optima are shown to equal the published closed-form bounds.

All results are proved without `sorry` and depend only on the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`); this is checked
continuously by `CausalOptim/Test/Smoke.lean`.

## Correspondence with the paper

* DAG over categorical variables — `CausalOptim.CausalDAG`
* NPSEM `w_i = F_{W_i}(pa_{W_i}, u_{W_i})` — `CausalOptim.SCM`
* Recursive evaluation `g*` — `SCM.eval`, `SCM.eval_eq`, `SCM.eval_unique`
* Response functions `f_W(·, r_W)` — `CausalOptim.RespFun`
* Proposition 1 — `SCM.proposition1`, `SCM.finite_canonicalPartition`
* Faithfulness of the discretisation — `SCM.eval_eq_evalR`
* Proposition 2 — `LR.obs_spliceDist_eq_mulVec`, `LR.condObs_eq_mulVec`,
  `LR.lamMat_mul_pMat`, `LR.isUnit_lamMat`
* Completeness ("no other constraints") — `LR.condObs_realizable`
* Proposition 3 — `Query.AtomicQuery.proposition3`, `Query.alphaR_mem_binary`
* Corollary 1 — `Query.corollary1`
* Proposition 4 (validity, Corollary 2) — `Bound.proposition4_valid`
* Proposition 4 (tightness) — `Bound.proposition4_tight`
* Symbolic bounds via dual certificates —
  `Bound.dual_certificate_le_lowerBound`, `Bound.upperBound_le_dual_certificate`
* Section 6.1 worked example — `Example.lowerBound_eq`,
  `Example.upperBound_eq`, `Example.riskDifference_bounds`
-/
