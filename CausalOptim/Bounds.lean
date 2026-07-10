/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael C. Sachs, Claude
-/
import CausalOptim.Queries
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Tight bounds via linear programming — Proposition 4

All the pieces are now on the table.  Proposition 2 says the data pin down
the unknown distribution `q` exactly through the linear constraints
`P q = p` — and through nothing else; Proposition 3 says the causal query
of interest is a linear functional `α ⬝ᵥ q`.  Bounding a nonidentifiable
causal effect is therefore a *linear program*:

  minimize/maximize `α ⬝ᵥ q`
  subject to `P *ᵥ q = p`, `B *ᵥ q ≥ d`, `q ≥ 0`, `∑ q = 1`

(the optional constraints `B *ᵥ q ≥ d` accommodate side information such as
monotonicity assumptions).  This chapter, formalising Section 5 of the
paper, proves that the optima of this program are exactly the best possible
bounds: *valid* — the query value of every compatible causal model lies
between them — and *tight* — both endpoints are achieved by actual
compatible models, so no narrower interval is correct.  A weak-duality
argument then explains the *symbolic* form of the bounds that the
`causaloptim` package outputs: every dual-feasible vector certifies a bound
that is a fixed linear expression in `(p, d)`, valid uniformly in the
observed distribution.

* `CausalOptim.Bound.feasibleSet`: the constraint set; a compact subset of
  the probability simplex (`isCompact_feasibleSet`).
* `CausalOptim.Bound.lowerBound` / `upperBound`: the optima.  They are
  *attained* (`exists_eq_lowerBound`, via the extreme value theorem), which
  is the paper's compactness argument in the proof of Proposition 4.
* `CausalOptim.Bound.proposition4_valid`: **validity** — the value of the
  causal query in *any* compatible causal model lies between the bounds.
  This is also Corollary 2: validity requires neither Condition 3 nor 4,
  since it holds for every model whose `𝓡`-side response-function
  distribution is feasible.
* `CausalOptim.Bound.proposition4_tight`: **tightness** — both bounds are
  attained by actual causal models compatible with the DAG and the observed
  conditional distribution `p` (via `LR.condObs_realizable`, the formal
  counterpart of Conditions 3–4 / "no other constraints").
* `CausalOptim.Bound.dual_certificate_le_lowerBound` /
  `upperBound_le_dual_certificate`: weak LP duality in certificate form.
  Any dual-feasible vector certifies a symbolic lower (upper) bound — a
  linear expression in `(p, d)` valid for **all** observed distributions.
  This is the statement that verifies the vertex-wise output of
  `causaloptim`: each enumerated dual vertex is such a certificate, and by
  tightness the best certificate coincides with the exact bound.
-/

open scoped Matrix

namespace CausalOptim

namespace Bound

variable {n : ℕ} {G : CausalDAG n} {val : Fin n → Type*}
  [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] [∀ i, Nonempty (val i)]
  {J : ℕ} {κ : Type*} [Fintype κ]

/-!
## The feasible set

The constraint set of the linear program: probability vectors `q`
reproducing the observed conditionals and satisfying the extra linear
constraints.  It is an intersection of the (compact) probability simplex
with finitely many closed half-spaces and hyperplanes, hence compact —
the topological fact from which everything below follows.
-/

section FeasibleSet

variable (p : LR.LAssign val J × LR.RAssign val J → ℝ)
  (Bmat : Matrix κ (LR.RespR G val J) ℝ) (d : κ → ℝ)

/-- The feasible set of the linear program: distributions `q` of the
`𝓡`-side response-function variables that reproduce the observed
conditional distribution `p` and satisfy the optional extra linear
constraints `B *ᵥ q ≥ d`. -/
def feasibleSet : Set (LR.RespR G val J → ℝ) :=
  {q | q ∈ stdSimplex ℝ (LR.RespR G val J) ∧ LR.pMat *ᵥ q = p ∧ d ≤ Bmat *ᵥ q}

omit [∀ (i : Fin n), Nonempty (val i)] in
/-- The dot product with a fixed vector is continuous. -/
theorem continuous_dotProduct (v : LR.RespR G val J → ℝ) :
    Continuous fun q : LR.RespR G val J → ℝ => v ⬝ᵥ q :=
  continuous_finsetSum _ fun γ _ => continuous_const.mul (continuous_apply γ)

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
/-- The feasible set is compact: it is a closed subset of the probability
simplex.  This is the compactness step in the paper's proof of
Proposition 4. -/
theorem isCompact_feasibleSet : IsCompact (feasibleSet p Bmat d) := by
  have heq : feasibleSet p Bmat d
      = stdSimplex ℝ (LR.RespR G val J)
        ∩ ({q | LR.pMat *ᵥ q = p} ∩ {q | d ≤ Bmat *ᵥ q}) := by
    ext q
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [heq]
  refine (isCompact_stdSimplex _ _).inter_right (IsClosed.inter ?_ ?_)
  · have : {q : LR.RespR G val J → ℝ | LR.pMat *ᵥ q = p}
        = ⋂ b, {q | (LR.pMat *ᵥ q) b = p b} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
    rw [this]
    exact isClosed_iInter fun b =>
      isClosed_eq (continuous_dotProduct (LR.pMat b)) continuous_const
  · have : {q : LR.RespR G val J → ℝ | d ≤ Bmat *ᵥ q}
        = ⋂ k, {q | d k ≤ (Bmat *ᵥ q) k} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun h k => h k, fun h k => h k⟩
    rw [this]
    exact isClosed_iInter fun k =>
      isClosed_le continuous_const (continuous_dotProduct (Bmat k))

end FeasibleSet

/-!
## The optima, and their attainment

The bounds are defined as the infimum and supremum of the query functional
over the feasible set.  By compactness and the extreme value theorem they
are honest minima and maxima — attained by specific feasible vectors — and
every feasible vector's query value lies between them.  Attainment is not a
technicality: it is what will let tightness produce an actual worst-case
model rather than a limiting sequence of them.
-/

section Bounds

variable (α : LR.RespR G val J → ℝ)
  (p : LR.LAssign val J × LR.RAssign val J → ℝ)
  (Bmat : Matrix κ (LR.RespR G val J) ℝ) (d : κ → ℝ)

/-- The lower bound: the minimum of the causal query `α ⬝ᵥ q` over the
feasible set. -/
noncomputable def lowerBound : ℝ :=
  sInf ((fun q => α ⬝ᵥ q) '' feasibleSet p Bmat d)

/-- The upper bound: the maximum of the causal query `α ⬝ᵥ q` over the
feasible set. -/
noncomputable def upperBound : ℝ :=
  sSup ((fun q => α ⬝ᵥ q) '' feasibleSet p Bmat d)

variable {α p Bmat d}

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
theorem isCompact_image :
    IsCompact ((fun q => α ⬝ᵥ q) '' feasibleSet p Bmat d) :=
  (isCompact_feasibleSet p Bmat d).image (continuous_dotProduct α)

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
/-- Validity, `q`-level: the query value of any feasible `q` is at least the
lower bound. -/
theorem lowerBound_le {q : LR.RespR G val J → ℝ} (hq : q ∈ feasibleSet p Bmat d) :
    lowerBound α p Bmat d ≤ α ⬝ᵥ q :=
  csInf_le isCompact_image.bddBelow ⟨q, hq, rfl⟩

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
/-- Validity, `q`-level: the query value of any feasible `q` is at most the
upper bound. -/
theorem le_upperBound {q : LR.RespR G val J → ℝ} (hq : q ∈ feasibleSet p Bmat d) :
    α ⬝ᵥ q ≤ upperBound α p Bmat d :=
  le_csSup isCompact_image.bddAbove ⟨q, hq, rfl⟩

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
/-- The lower bound is attained: the extreme value theorem step of the
paper's proof of Proposition 4. -/
theorem exists_eq_lowerBound (hne : (feasibleSet p Bmat d).Nonempty) :
    ∃ q ∈ feasibleSet p Bmat d, α ⬝ᵥ q = lowerBound α p Bmat d := by
  obtain ⟨q, hq, hval⟩ := isCompact_image.sInf_mem (hne.image _)
  exact ⟨q, hq, hval⟩

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
/-- The upper bound is attained. -/
theorem exists_eq_upperBound (hne : (feasibleSet p Bmat d).Nonempty) :
    ∃ q ∈ feasibleSet p Bmat d, α ⬝ᵥ q = upperBound α p Bmat d := by
  obtain ⟨q, hq, hval⟩ := isCompact_image.sSup_mem (hne.image _)
  exact ⟨q, hq, hval⟩

end Bounds

/-!
## Validity and tightness

`Compatible` packages what it means for a causal model with independent
sides to agree with what we observe.  The two directions of Proposition 4
are two directions of a correspondence between compatible models and
feasible vectors: every compatible model has feasible `μR` (by
Proposition 2), giving *validity* — its query value obeys the bounds; and
every feasible `q` is the `μR` of a compatible model (by completeness),
which applied to the attaining vectors gives *tightness* — the bounds are
achieved.  Validity uses no completeness at all, which is the content of
Corollary 2: the bounds remain valid even when the worst-case-confounding
conditions fail.
-/

section Proposition4

variable {α : LR.RespR G val J → ℝ}
  {p : LR.LAssign val J × LR.RAssign val J → ℝ}
  {Bmat : Matrix κ (LR.RespR G val J) ℝ} {d : κ → ℝ}

/-- A causal model with independent sides is *compatible* with the observed
conditional distribution `p` and the extra constraints `(B, d)` if its
distributions are probability vectors, the left-hand side has everywhere
positive probability, its observed conditionals equal `p`, and its `𝓡`-side
response-function distribution satisfies the extra constraints. -/
structure Compatible (μL : LR.RespL G val J → ℝ) (μR : LR.RespR G val J → ℝ)
    (p : LR.LAssign val J × LR.RAssign val J → ℝ)
    (Bmat : Matrix κ (LR.RespR G val J) ℝ) (d : κ → ℝ) : Prop where
  memL : μL ∈ stdSimplex ℝ (LR.RespL G val J)
  memR : μR ∈ stdSimplex ℝ (LR.RespR G val J)
  posL : ∀ wL, LR.obsL μL wL ≠ 0
  obsMatch : ∀ b, LR.condObs μL μR b = p b
  extra : d ≤ Bmat *ᵥ μR

omit [∀ (i : Fin n), Nonempty (val i)] [Fintype κ] in
/-- A compatible model has feasible `μR` (via Proposition 2, `p = P q`). -/
theorem Compatible.feasible {μL μR} (h : Compatible μL μR p Bmat d) :
    μR ∈ feasibleSet p Bmat d := by
  refine ⟨h.memR, funext fun b => ?_, h.extra⟩
  rw [← LR.condObs_eq_mulVec μL μR b (h.posL b.1), h.obsMatch b]

omit [Fintype κ] in
/-- Conversely, every feasible `q` arises from a compatible model: take the
uniform distribution on the `𝓛`-side (Proposition 2, completeness). -/
theorem compatible_of_feasible {q : LR.RespR G val J → ℝ}
    (hq : q ∈ feasibleSet p Bmat d) :
    Compatible (uniformDist (LR.RespL G val J)) q p Bmat d := by
  refine ⟨uniformDist_mem_stdSimplex _, hq.1,
    fun wL => (LR.obsL_uniform_pos wL).ne', fun b => ?_, hq.2.2⟩
  rw [LR.condObs_eq_mulVec _ q b (LR.obsL_uniform_pos b.1).ne', hq.2.1]

omit [Fintype κ] in
/-- **Proposition 4, validity** (and **Corollary 2**): the value of a causal
query satisfying the conditions of Proposition 3 in *any* compatible causal
model lies between `lowerBound` and `upperBound`.  Note that no analogue of
Conditions 3–4 is assumed: as in Corollary 2, the bounds are valid for every
compatible model, tightness being the only part that uses completeness. -/
theorem proposition4_valid (Q : Query.AtomicQuery G val) (hQ : Q.OnlyR J)
    (hα : α = Q.alphaR J) {μL μR} (h : Compatible μL μR p Bmat d) :
    lowerBound α p Bmat d ≤ Q.prob (LR.spliceDist μL μR)
      ∧ Q.prob (LR.spliceDist μL μR) ≤ upperBound α p Bmat d := by
  rw [Q.proposition3 hQ h.memL μR, ← hα]
  exact ⟨lowerBound_le h.feasible, le_upperBound h.feasible⟩

omit [Fintype κ] in
/-- **Proposition 4, tightness**: both bounds are attained by causal models
compatible with the DAG, the observed conditionals `p`, and the constraints
`(B, d)`.  Together with validity this shows the procedure yields *tight*
symbolic bounds. -/
theorem proposition4_tight (Q : Query.AtomicQuery G val) (hQ : Q.OnlyR J)
    (hα : α = Q.alphaR J) (hne : (feasibleSet (G := G) p Bmat d).Nonempty) :
    (∃ μL μR, Compatible μL μR p Bmat d
        ∧ Q.prob (LR.spliceDist μL μR) = lowerBound α p Bmat d)
      ∧ ∃ μL μR, Compatible μL μR p Bmat d
        ∧ Q.prob (LR.spliceDist μL μR) = upperBound α p Bmat d := by
  constructor
  · obtain ⟨q, hq, hval⟩ := exists_eq_lowerBound (α := α) hne
    have hc := compatible_of_feasible hq
    exact ⟨_, q, hc, by rw [Q.proposition3 hQ hc.memL q, ← hα, hval]⟩
  · obtain ⟨q, hq, hval⟩ := exists_eq_upperBound (α := α) hne
    have hc := compatible_of_feasible hq
    exact ⟨_, q, hc, by rw [Q.proposition3 hQ hc.memL q, ← hα, hval]⟩

end Proposition4

/-!
## Weak-duality certificates: the symbolic bounds

The optima above are defined for one observed `p` at a time, yet
`causaloptim` prints *formulas* — expressions like
`p{X=1, Y=1} + p{X=0, Y=0} − 1` valid for every dataset.  Weak LP duality
explains how: any triple `(y, z, u)` satisfying the dual constraints
certifies the linear expression `y ⬝ᵥ p + z + u ⬝ᵥ d` as a bound,
*uniformly in `p` and `d`*.  The vertex enumeration performed by the
package produces finitely many such certificates whose best member, by
tightness, coincides with the exact optimum.  Verifying a `causaloptim`
output in Lean therefore reduces to checking its finitely many dual
vertices against these two theorems — exactly what the worked example of
the next chapter does.
-/

section WeakDuality

variable {α : LR.RespR G val J → ℝ}
  {p : LR.LAssign val J × LR.RAssign val J → ℝ}
  {Bmat : Matrix κ (LR.RespR G val J) ℝ} {d : κ → ℝ}

omit [∀ (i : Fin n), Nonempty (val i)] in
/-- Weak duality, certificate form: a dual-feasible triple
`(y, z, u)` — `y` free (for `P *ᵥ q = p`), `z` free (for `∑ q = 1`),
`u ≥ 0` (for `B *ᵥ q ≥ d`) with `y ᵥ* P + z + u ᵥ* B ≤ α` — certifies the
symbolic lower bound `y ⬝ᵥ p + z + u ⬝ᵥ d` for every feasible `q`.
The symbolic bounds output by `causaloptim` are the certificates obtained
from the vertices of this dual constraint set. -/
theorem dual_certificate_le (y : LR.LAssign val J × LR.RAssign val J → ℝ)
    (z : ℝ) (u : κ → ℝ) (hu : 0 ≤ u)
    (hcert : y ᵥ* LR.pMat + Function.const _ z + u ᵥ* Bmat ≤ α)
    {q : LR.RespR G val J → ℝ} (hq : q ∈ feasibleSet p Bmat d) :
    y ⬝ᵥ p + z + u ⬝ᵥ d ≤ α ⬝ᵥ q := by
  have hconst : Function.const (LR.RespR G val J) z ⬝ᵥ q = z := by
    simp only [dotProduct, Function.const_apply]
    rw [← Finset.mul_sum, hq.1.2, mul_one]
  calc y ⬝ᵥ p + z + u ⬝ᵥ d
      ≤ y ⬝ᵥ p + z + u ⬝ᵥ (Bmat *ᵥ q) := by
        have hd : u ⬝ᵥ d ≤ u ⬝ᵥ (Bmat *ᵥ q) := by
          rw [dotProduct_comm u d, dotProduct_comm u (Bmat *ᵥ q)]
          exact dotProduct_le_dotProduct_of_nonneg_right hq.2.2 hu
        linarith
    _ = (y ᵥ* LR.pMat + Function.const _ z + u ᵥ* Bmat) ⬝ᵥ q := by
        rw [add_dotProduct, add_dotProduct, ← Matrix.dotProduct_mulVec,
          ← Matrix.dotProduct_mulVec, hq.2.1, hconst]
    _ ≤ α ⬝ᵥ q :=
        dotProduct_le_dotProduct_of_nonneg_right hcert fun γ => hq.1.1 γ

omit [∀ (i : Fin n), Nonempty (val i)] in
/-- A dual-feasible certificate bounds the exact lower bound from below:
the "valid" half of the vertex-enumeration representation of the symbolic
bounds. -/
theorem dual_certificate_le_lowerBound (hne : (feasibleSet (G := G) p Bmat d).Nonempty)
    (y : LR.LAssign val J × LR.RAssign val J → ℝ) (z : ℝ) (u : κ → ℝ) (hu : 0 ≤ u)
    (hcert : y ᵥ* LR.pMat + Function.const _ z + u ᵥ* Bmat ≤ α) :
    y ⬝ᵥ p + z + u ⬝ᵥ d ≤ lowerBound α p Bmat d :=
  le_csInf (hne.image _) fun _ ⟨_q, hq, hval⟩ =>
    hval ▸ dual_certificate_le y z u hu hcert hq

omit [∀ (i : Fin n), Nonempty (val i)] in
/-- The dual certificate form for upper bounds: `u ≤ 0` (the multiplier of
the `≥` constraint in a maximisation problem) with
`α ≤ y ᵥ* P + z + u ᵥ* B` certifies `α ⬝ᵥ q ≤ y ⬝ᵥ p + z + u ⬝ᵥ d`;
proved by applying the lower-bound version to `-α`. -/
theorem upperBound_le_dual_certificate (hne : (feasibleSet (G := G) p Bmat d).Nonempty)
    (y : LR.LAssign val J × LR.RAssign val J → ℝ) (z : ℝ) (u : κ → ℝ) (hu : u ≤ 0)
    (hcert : α ≤ y ᵥ* LR.pMat + Function.const _ z + u ᵥ* Bmat) :
    upperBound α p Bmat d ≤ y ⬝ᵥ p + z + u ⬝ᵥ d :=
  csSup_le (hne.image _) fun _ ⟨q, hq, hval⟩ => by
    rw [← hval]
    have h := dual_certificate_le (α := -α) (-y) (-z) (-u) (by simpa using hu)
      (fun γ => by
        have hγ := hcert γ
        simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_vecMul,
          Function.const_apply] at hγ ⊢
        linarith)
      hq
    have hy : (-y) ⬝ᵥ p = -(y ⬝ᵥ p) := by rw [neg_dotProduct]
    have hu' : (-u) ⬝ᵥ d = -(u ⬝ᵥ d) := by rw [neg_dotProduct]
    have hα : (-α) ⬝ᵥ q = -(α ⬝ᵥ q) := by rw [neg_dotProduct]
    rw [hy, hu', hα] at h
    linarith

end WeakDuality

end Bound

end CausalOptim
