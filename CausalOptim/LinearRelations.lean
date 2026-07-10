/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael C. Sachs, Claude
-/
import CausalOptim.SCM.ResponseFunction
import CausalOptim.Probability.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear relations — Proposition 2

Proposition 1 replaced the arbitrary latent structure of a causal model by
a single finite random vector: the response-function variables `R`.  This
chapter proves the paper's Proposition 2 — the observed-data distribution
is a *linear* function `p = P q` of the joint distribution `q` of those
variables, for an explicit zero–one matrix `P` determined by the graph.
Just as important is the converse, the paper's "there are no other
constraints" clause: *every* probability vector `q` arises from some
causal model compatible with the graph, so linearity is all the data will
ever tell us about `q`.  Together the two facts turn "what does `p` imply
about the model?" into a system of linear equations, and set the stage for
the linear programs of Proposition 4.

The observed variables are split into a "left" set `𝓛`
(indices `< J`) and a "right" set `𝓡` (indices `≥ J`), the variables being
topologically ordered with `𝓛` first.  The paper's four conditions are
represented as follows.

* **Condition 1** (edges between `𝓛` and `𝓡` are directed `𝓛 → 𝓡`) holds by
  construction: parents have smaller indices, so a variable in `𝓛` can only
  have parents in `𝓛`.
* **Condition 2** (no unmeasured common cause across the two sides) is the
  hypothesis that the joint distribution of the response-function variables
  is a product `μL ⊗ μR` across the split (`spliceDist`).
* **Conditions 3–4** (worst-case confounding within each side) correspond to
  quantifying over *all* joint distributions `μL`, `μR`; the paper's
  "there are no other constraints" clause becomes the realisability theorem
  `condObs_realizable`: *every* `q` in the simplex arises from a compatible
  model, whose observed conditional distribution is then exactly `P *ᵥ q`.

Main statements, in the paper's notation (`b = (w_𝓛, w_𝓡)` indexes `ν(W)`,
`γ` indexes `ν(R_𝓡)`, `q = μR`):

* `CausalOptim.LR.condObs_eq_mulVec` : `p = P q`
* `CausalOptim.LR.obs_spliceDist_eq_mulVec` : `p* = P* q`
* `CausalOptim.LR.lamMat_mul_pMat` : `Λ P = P*`
* `CausalOptim.LR.isUnit_lamMat` : `Λ` is invertible (under positivity)
* `CausalOptim.LR.condObs_realizable` : every `q` in the simplex is realised
  by a causal model compatible with the DAG, with observed conditionals `P q`.
-/

open scoped Matrix

namespace CausalOptim

namespace LR

variable {n : ℕ} {G : CausalDAG n} {val : Fin n → Type*}

/-!
## The `𝓛`/`𝓡` split

The paper divides the observed variables into a left set `𝓛` — typically
exogenous covariates or an instrument — and a right set `𝓡` containing the
exposure and the outcome.  Since the variables are topologically ordered
with `𝓛` first, the split is given by a single cut point `J`: indices below
`J` are on the left, the rest on the right.  Everything in this chapter —
assignments, response functions, distributions — comes in an `𝓛`-version
and an `𝓡`-version.
-/

/-- Indices of the left-hand side `𝓛`: the first `J` variables. -/
abbrev LIdx (n J : ℕ) : Type :=
  {i : Fin n // i.val < J}

/-- Indices of the right-hand side `𝓡`: the remaining variables. -/
abbrev RIdx (n J : ℕ) : Type :=
  {i : Fin n // ¬ i.val < J}

variable (val) in
/-- A value assignment `w_𝓛 ∈ ν(W_𝓛)` to the left-hand side. -/
abbrev LAssign (J : ℕ) : Type _ :=
  ∀ i : LIdx n J, val i

variable (val) in
/-- A value assignment `w_𝓡 ∈ ν(W_𝓡)` to the right-hand side. -/
abbrev RAssign (J : ℕ) : Type _ :=
  ∀ i : RIdx n J, val i

variable (G val) in
/-- A response-function assignment `r_𝓛 ∈ ν(R_𝓛)` to the left-hand side. -/
abbrev RespL (J : ℕ) : Type _ :=
  ∀ i : LIdx n J, RespFun G val i

variable (G val) in
/-- A response-function assignment `r_𝓡 ∈ ν(R_𝓡)` to the right-hand side. -/
abbrev RespR (J : ℕ) : Type _ :=
  ∀ i : RIdx n J, RespFun G val i

/-!
## Splicing assignments across the split

A full assignment (of values, or of response functions) is the same thing
as a pair of side assignments; `splice` and the two `restrict` maps convert
back and forth, and `spliceEquiv` packages the conversion as a bijection.
This little toolkit is what lets sums over the full latent space factor
into an `𝓛`-sum times an `𝓡`-sum in the proofs below.
-/

section Splice

variable {f : Fin n → Type*} {J : ℕ}

/-- Splice a left-hand and a right-hand dependent vector into a full one. -/
def splice (xL : ∀ i : LIdx n J, f i) (xR : ∀ i : RIdx n J, f i) (i : Fin n) : f i :=
  if h : i.val < J then xL ⟨i, h⟩ else xR ⟨i, h⟩

/-- Restrict a full dependent vector to the left-hand side. -/
def restrictL (x : ∀ i, f i) : ∀ i : LIdx n J, f i :=
  fun i => x i

/-- Restrict a full dependent vector to the right-hand side. -/
def restrictR (x : ∀ i, f i) : ∀ i : RIdx n J, f i :=
  fun i => x i

@[simp] theorem splice_of_lt (xL : ∀ i : LIdx n J, f i) (xR : ∀ i : RIdx n J, f i)
    {i : Fin n} (h : i.val < J) :
    splice xL xR i = xL ⟨i, h⟩ :=
  dif_pos h

@[simp] theorem splice_of_not_lt (xL : ∀ i : LIdx n J, f i) (xR : ∀ i : RIdx n J, f i)
    {i : Fin n} (h : ¬ i.val < J) :
    splice xL xR i = xR ⟨i, h⟩ :=
  dif_neg h

@[simp] theorem restrictL_splice (xL : ∀ i : LIdx n J, f i) (xR : ∀ i : RIdx n J, f i) :
    restrictL (splice xL xR) = xL := by
  funext i
  show splice xL xR (i : Fin n) = xL i
  exact dif_pos i.2

@[simp] theorem restrictR_splice (xL : ∀ i : LIdx n J, f i) (xR : ∀ i : RIdx n J, f i) :
    restrictR (splice xL xR) = xR := by
  funext i
  show splice xL xR (i : Fin n) = xR i
  exact dif_neg i.2

theorem splice_restrict (x : ∀ i, f i) :
    splice (restrictL (J := J) x) (restrictR (J := J) x) = x := by
  funext i
  by_cases h : i.val < J
  · exact dif_pos h
  · exact dif_neg h

/-- Splicing as an equivalence between pairs of side vectors and full
vectors. -/
def spliceEquiv (f : Fin n → Type*) (J : ℕ) :
    ((∀ i : LIdx n J, f i) × (∀ i : RIdx n J, f i)) ≃ (∀ i, f i) where
  toFun x := splice x.1 x.2
  invFun x := (restrictL x, restrictR x)
  left_inv x := by
    show (restrictL (splice x.1 x.2), restrictR (splice x.1 x.2)) = x
    rw [restrictL_splice, restrictR_splice]
  right_inv x := splice_restrict x

theorem splice_eq_splice_iff {xL yL : ∀ i : LIdx n J, f i} {xR yR : ∀ i : RIdx n J, f i} :
    splice xL xR = splice yL yR ↔ xL = yL ∧ xR = yR := by
  constructor
  · intro h
    have hL := congrArg (restrictL (J := J)) h
    have hR := congrArg (restrictR (J := J)) h
    simp only [restrictL_splice, restrictR_splice] at hL hR
    exact ⟨hL, hR⟩
  · rintro ⟨rfl, rfl⟩; rfl

end Splice

/-!
## Staged evaluation

Because all cross-edges point `𝓛 → 𝓡` (Condition 1, true by construction
in the topological order), the model can be evaluated in two stages: first
solve the `𝓛`-side from its own response functions alone (`evalL`), then
solve the `𝓡`-side treating the left-hand values as fixed inputs (`gEval`,
the paper's `g_{W}(w_𝓛, r_𝓡)`).  The staged-evaluation identity
`splice_evalL_gEval` says the two stages together agree with solving all
the structural equations at once — the structural heart of Proposition 2,
because it is what makes the observed distribution factor along the split.
-/

section Eval

variable {J : ℕ}

/-- Parents of a left-hand-side variable are on the left-hand side: this is
the paper's Condition 1, which holds by construction in the topological
order. -/
theorem parents_left {i : Fin n} (hi : i.val < J) {j : Fin n} (hj : j ∈ G.parents i) :
    j.val < J :=
  lt_trans (G.parents_lt hj) hi

/-- Recursive evaluation of the left-hand side.  Well-defined because the
parents of `𝓛`-variables are `𝓛`-variables (Condition 1). -/
def evalL (rL : RespL G val J) (i : LIdx n J) : val i :=
  rL i (fun j => evalL rL ⟨j, parents_left i.2 j.2⟩)
termination_by i.val.val
decreasing_by exact G.parents_lt j.2

/-- The defining equation of `evalL`. -/
theorem evalL_eq (rL : RespL G val J) (i : LIdx n J) :
    evalL rL i = rL i (fun j => evalL rL ⟨j, parents_left i.2 j.2⟩) := by
  rw [evalL]

/-- The paper's `g_{W_i}(w_𝓛, r_𝓡)`: recursive evaluation of the right-hand
side with the left-hand side clamped to the values `w_𝓛`. -/
def gEval (wL : LAssign val J) (rR : RespR G val J) (i : RIdx n J) : val i :=
  rR i (fun j => if h : (j : Fin n).val < J then wL ⟨j, h⟩ else gEval wL rR ⟨j, h⟩)
termination_by i.val.val
decreasing_by exact G.parents_lt j.2

/-- The staged-evaluation identity: jointly evaluating all structural
equations agrees with first evaluating the left-hand side from `r_𝓛` and
then the right-hand side from `(w_𝓛, r_𝓡)`.  This is the structural heart of
Proposition 2. -/
theorem splice_evalL_gEval (rL : RespL G val J) (rR : RespR G val J) :
    splice (evalL rL) (gEval (evalL rL) rR) = evalR (splice rL rR) := by
  apply evalR_unique
  intro i
  by_cases h : i.val < J
  · rw [splice_of_lt _ _ h, splice_of_lt _ _ h, evalL]
    congr 1
    funext j
    rw [PaAssign.restrict_apply, splice_of_lt _ _ (parents_left h j.2)]
  · rw [splice_of_not_lt _ _ h, splice_of_not_lt _ _ h, gEval]
    congr 1

end Eval

/-!
## The matrices `P`, `P*`, `Λ`, and Proposition 2

Now probability enters.  Under Condition 2 the joint response-function
distribution is a product `μL ⊗ μR` across the split (`spliceDist`), and
the observed data distribution is its pushforward along evaluation
(`obs`).  The matrix `P` has a row for each observed data pattern
`b = (w_𝓛, w_𝓡)` and a column for each `𝓡`-side response-function
assignment `γ`, with `P_{bγ} = 1` exactly when `γ` produces `w_𝓡` from
`w_𝓛`.  Proposition 2 then comes in two forms — `p* = P* q` for the joint
observed distribution and `p = P q` for the conditional one — related by
the diagonal matrix `Λ` of left-hand-side probabilities, which is
invertible whenever every `w_𝓛` has positive probability, so the two forms
carry the same information.
-/

section Distributions

variable [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] {J : ℕ}

/-- The observed-data distribution `p{W = w}` induced by a joint distribution
`μ` of the response-function variables: the pushforward of `μ` along the
recursive evaluation map. -/
def obs (μ : RespAssign G val → ℝ) : FullAssign val → ℝ :=
  pushforward (fun r => (evalR r : FullAssign val)) μ

/-- The joint response-function distribution with independent sides
(the paper's Condition 2): `p{R_𝓛 = r_𝓛, R_𝓡 = r_𝓡} = p{R_𝓛 = r_𝓛} p{R_𝓡 = r_𝓡}`. -/
def spliceDist (μL : RespL G val J → ℝ) (μR : RespR G val J → ℝ) :
    RespAssign G val → ℝ :=
  fun r => μL (restrictL r) * μR (restrictR r)

theorem spliceDist_mem_stdSimplex {μL : RespL G val J → ℝ} {μR : RespR G val J → ℝ}
    (hμL : μL ∈ stdSimplex ℝ (RespL G val J)) (hμR : μR ∈ stdSimplex ℝ (RespR G val J)) :
    spliceDist μL μR ∈ stdSimplex ℝ (RespAssign G val) := by
  have h := prodDist_mem_stdSimplex μL μR hμL hμR
  refine ⟨fun r => h.1 (restrictL r, restrictR r), ?_⟩
  rw [← h.2]
  exact Fintype.sum_equiv (spliceEquiv (fun i => RespFun G val i) J).symm _ _ fun r => rfl

/-- The marginal distribution `p{W_𝓛 = w_𝓛}` of the observed left-hand side. -/
def obsL (μL : RespL G val J → ℝ) : LAssign val J → ℝ :=
  pushforward (fun rL => (evalL rL : LAssign val J)) μL

/-- The paper's matrix `P ∈ {0,1}^{B × ℵ_𝓡}`:
`P_{bγ} = 1` iff `g(w_{b,𝓛}, r_γ) = w_{b,𝓡}`. -/
def pMat : Matrix (LAssign val J × RAssign val J) (RespR G val J) ℝ :=
  fun b γ => if (gEval b.1 γ : RAssign val J) = b.2 then 1 else 0

/-- The paper's matrix `P* ∈ [0,1]^{B × ℵ_𝓡}`, relating the *joint* observed
distribution to `q`: `P*_{bγ} = p{W_𝓛 = w_{b,𝓛}} P_{bγ}`. -/
def pStarMat (μL : RespL G val J → ℝ) :
    Matrix (LAssign val J × RAssign val J) (RespR G val J) ℝ :=
  fun b γ => obsL μL b.1 * pMat b γ

/-- The paper's diagonal matrix `Λ ∈ [0,1]^{B × B}` with entries
`p{W_𝓛 = w_{b,𝓛}}`. -/
def lamMat [DecidableEq (LAssign val J × RAssign val J)] (μL : RespL G val J → ℝ) :
    Matrix (LAssign val J × RAssign val J) (LAssign val J × RAssign val J) ℝ :=
  Matrix.diagonal (fun b => obsL μL b.1)

/-- The observed conditional distribution `p_b = p{W_𝓡 = w_{b,𝓡} | W_𝓛 = w_{b,𝓛}}`
of a model with independent sides. -/
noncomputable def condObs (μL : RespL G val J → ℝ) (μR : RespR G val J → ℝ)
    (b : LAssign val J × RAssign val J) : ℝ :=
  obs (spliceDist μL μR) (splice b.1 b.2) / obsL μL b.1

/-- **Proposition 2, joint form**: `p* = P* q`.  The joint observed
distribution is linear in the distribution `q = μR` of the right-hand-side
response-function variables. -/
theorem obs_spliceDist_eq_mulVec (μL : RespL G val J → ℝ) (μR : RespR G val J → ℝ)
    (b : LAssign val J × RAssign val J) :
    obs (spliceDist μL μR) (splice b.1 b.2) = (pStarMat μL *ᵥ μR) b := by
  obtain ⟨wL, wR⟩ := b
  calc obs (spliceDist μL μR) (splice wL wR)
      -- Reindex the sum over `ν(R)` by pairs `(r_𝓛, r_𝓡)` and factor the
      -- summand, using the staged-evaluation identity.
      = ∑ x : RespL G val J × RespR G val J,
          (if evalL x.1 = wL then μL x.1 else 0)
            * (if (gEval wL x.2 : RAssign val J) = wR then μR x.2 else 0) := by
        rw [obs, pushforward_apply, Finset.sum_filter]
        refine (Fintype.sum_equiv (spliceEquiv (fun i => RespFun G val i) J) _ _ ?_).symm
        rintro ⟨rl, rr⟩
        show (if evalL rl = wL then μL rl else 0)
              * (if (gEval wL rr : RAssign val J) = wR then μR rr else 0)
            = if (evalR (splice rl rr) : FullAssign val) = splice wL wR
              then spliceDist μL μR (splice rl rr) else 0
        have hiff : (evalR (splice rl rr) : FullAssign val) = splice wL wR
            ↔ evalL rl = wL ∧ (gEval wL rr : RAssign val J) = wR := by
          rw [← splice_evalL_gEval, splice_eq_splice_iff]
          constructor
          · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
          · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
        rw [ite_zero_mul_ite_zero, spliceDist, restrictL_splice, restrictR_splice]
        exact if_congr hiff.symm rfl rfl
    _ = ∑ rl : RespL G val J, ∑ rr : RespR G val J,
          (if evalL rl = wL then μL rl else 0)
            * (if (gEval wL rr : RAssign val J) = wR then μR rr else 0) :=
        Fintype.sum_prod_type _
    _ = (∑ rl, if evalL rl = wL then μL rl else 0)
          * (∑ rr, if (gEval wL rr : RAssign val J) = wR then μR rr else 0) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = (pStarMat μL *ᵥ μR) (wL, wR) := by
        have rhs :
            (pStarMat μL *ᵥ μR) (wL, wR)
              = obsL μL wL * ∑ γ, if (gEval wL γ : RAssign val J) = wR then μR γ else 0 := by
          simp only [Matrix.mulVec, dotProduct, pStarMat, pMat, Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => by rw [mul_assoc, boole_mul]
        rw [rhs, obsL, pushforward_apply, Finset.sum_filter]

/-- `P* q` factors through `P q`: `(P* q)_b = p{W_𝓛 = w_{b,𝓛}} (P q)_b`. -/
theorem pStarMat_mulVec (μL : RespL G val J → ℝ) (μR : RespR G val J → ℝ)
    (b : LAssign val J × RAssign val J) :
    (pStarMat μL *ᵥ μR) b = obsL μL b.1 * (pMat *ᵥ μR) b := by
  simp only [Matrix.mulVec, dotProduct, pStarMat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

/-- **Proposition 2, conditional form**: `p = P q`.  Wherever the left-hand
side has positive probability, the observed conditional distribution of a
model with independent sides is the matrix `P` applied to the distribution
`q = μR` of the `𝓡`-side response-function variables. -/
theorem condObs_eq_mulVec (μL : RespL G val J → ℝ) (μR : RespR G val J → ℝ)
    (b : LAssign val J × RAssign val J) (hb : obsL μL b.1 ≠ 0) :
    condObs μL μR b = (pMat *ᵥ μR) b := by
  rw [condObs, obs_spliceDist_eq_mulVec, pStarMat_mulVec,
    mul_comm, mul_div_assoc, div_self hb, mul_one]

/-- **Proposition 2, `Λ P = P*`**: the diagonal matrix of left-hand-side
probabilities carries `P` to `P*`. -/
theorem lamMat_mul_pMat [DecidableEq (LAssign val J × RAssign val J)]
    (μL : RespL G val J → ℝ) :
    lamMat μL * pMat = pStarMat (G := G) μL := by
  ext b γ
  rw [lamMat, Matrix.diagonal_mul, pStarMat]

/-- **Proposition 2, invertibility of `Λ`**: if every left-hand-side value
assignment has positive probability, `Λ` is invertible, so the joint form
`p* = P* q` and the conditional form `p = P q` carry the same information. -/
theorem isUnit_lamMat [DecidableEq (LAssign val J × RAssign val J)]
    (μL : RespL G val J → ℝ) (hpos : ∀ wL, obsL μL wL ≠ 0) :
    IsUnit (lamMat (G := G) (val := val) (J := J) μL) := by
  rw [Matrix.isUnit_iff_isUnit_det, lamMat, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun b _ => hpos b.1

end Distributions

/-!
## Completeness: there are no other constraints

Linearity alone would only give *valid* bounds; for *tight* ones we must
know that nothing further about `q` can be deduced from the data.  This is
the realizability theorem: every probability vector `q` on the `𝓡`-side
response functions is the `μR` of an actual causal model compatible with
the DAG (take the uniform distribution on the `𝓛`-side, which makes every
left-hand pattern observable).  Whatever `q` the linear constraints allow,
some model produces — so the feasible set of Proposition 4 is exactly the
set of candidate truths.
-/

section Realizability

variable [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] [∀ i, Nonempty (val i)] {J : ℕ}

omit [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] [∀ i, Nonempty (val i)] in
/-- Left-hand-side evaluation is surjective: any `w_𝓛` is realised, e.g. by
the constant response functions. -/
theorem evalL_surjective :
    Function.Surjective (fun rL : RespL G val J => (evalL rL : LAssign val J)) := by
  intro wL
  refine ⟨fun i => fun _ => wL i, funext fun i => ?_⟩
  show evalL (fun i _ => wL i) i = wL i
  exact evalL_eq _ i

/-- If the `𝓛`-side response functions are uniformly distributed, every
left-hand-side value assignment has positive probability. -/
theorem obsL_uniform_pos (wL : LAssign val J) :
    0 < obsL (G := G) (uniformDist (RespL G val J)) wL := by
  obtain ⟨rL, hrL⟩ := evalL_surjective (G := G) (val := val) (J := J) wL
  refine Finset.sum_pos' (fun r _ => (uniformDist_pos _ r).le) ⟨rL, ?_, uniformDist_pos _ rL⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrL⟩

/-- **Proposition 2, completeness ("there are no other constraints")**:
every probability vector `q` on the `𝓡`-side response functions is realised
by a causal model compatible with the DAG — with independent sides, hence
satisfying the paper's Conditions 1–4 — whose observed conditional
distribution is exactly `P q`.  This is the ingredient that makes the bounds
of Proposition 4 *tight*. -/
theorem condObs_realizable (q : RespR G val J → ℝ) (hq : q ∈ stdSimplex ℝ (RespR G val J)) :
    ∃ μL μR : _,
      μL ∈ stdSimplex ℝ (RespL G val J) ∧ μR ∈ stdSimplex ℝ (RespR G val J) ∧
      μR = q ∧ ∀ b, condObs (G := G) μL μR b = (pMat *ᵥ q) b := by
  refine ⟨uniformDist _, q, uniformDist_mem_stdSimplex _, hq, rfl, fun b => ?_⟩
  exact condObs_eq_mulVec _ q b (obsL_uniform_pos b.1).ne'

end Realizability

end LR

end CausalOptim
