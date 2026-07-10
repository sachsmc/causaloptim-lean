/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael C. Sachs, Claude
-/
import CausalOptim.LinearRelations

/-!
# Causal queries are linear — Proposition 3

Proposition 2 made the *data* linear in the unknown `q`.  For the bounding
problem to become a linear program, the *target* must be linear in `q` as
well.  This chapter shows that it is: the probability of any atomic causal
query — a conjunction of counterfactual and factual statements, general
enough to express nested, path-dependent counterfactuals — is `α ⬝ᵥ q` for
an explicit vector `α` with entries in `{0, 1}` (Proposition 3), and linear
combinations of such probabilities, like a causal risk difference, are
linear too (Corollary 1).  The reason is pleasantly simple: once the latent
structure is a discrete random vector `R`, a counterfactual statement
either holds or fails *deterministically* given `R = r`, so its probability
is the total mass of the satisfying set `Γ(Q)` — a sum of coordinates
of `q`.

This chapter formalises Section 4 of the paper:

* `CausalOptim.Query.Intervention`: a path-dependent intervention — the
  paper's interventional matrices `A_i`, whose entry `a_{lj}` optionally
  forces variable `l` to a value when reached through the path (edge
  sequence) `j`.  Path dependence is what allows nested counterfactuals such
  as `W₃(W₂(W₁ = 0), W₁ = 1)`.
* `CausalOptim.Query.hEval`: the paper's recursive functional expression
  `h^{A_i}_{W_l}(r, j)`, evaluating a potential outcome by consulting the
  intervention first and otherwise recursing into the parents with an
  extended path.  With the empty intervention it coincides with factual
  evaluation (`hEval_none`).
* `CausalOptim.Query.AtomicQuery`: an atomic query as in Equation (1) of the
  paper: a conjunction of potential-outcome statements
  `h^{A_{i_p}}(R, W_{i_p}) = w_{i_p}` and factual statements
  `g_{W_{j_o}}(R) = w_{j_o}`, with probability `prob`.
* `CausalOptim.Query.OnlyR`: the semantic content of the paper's
  Conditions 5–6 — the query event is determined by the `𝓡`-side
  response-function variables.  (When `𝓛 = ∅`, i.e. `J = 0`, this holds
  automatically: `onlyR_of_J_eq_zero`.)
* `CausalOptim.Query.proposition3`: an atomic query satisfying `OnlyR` has
  `Q = α ⬝ᵥ q` for the binary vector `α = 𝟙_{Γ_𝓡(Q)}`.
* `CausalOptim.Query.corollary1`: real linear combinations of such atomic
  queries (e.g. causal risk differences) are again linear in `q`.
-/

open scoped Matrix

namespace CausalOptim

namespace Query

variable {n : ℕ} {G : CausalDAG n} {val : Fin n → Type*}

/-!
## Path-dependent interventions and potential outcomes

An intervention in this framework may depend not just on *which* variable
is reached but on *how* it is reached: the paper's interventional matrices
`A` assign an optional forced value to each variable for each downstream
path.  This generality is what lets a single recursion express nested
counterfactuals such as `W₃(W₂(W₁ = 0), W₁ = 1)`, where `W₁` is set to
different values on different paths.  The functional expression `hEval`
evaluates a potential outcome under such an intervention: consult `A`
first, and only fall back to the response function — recursing into the
parents with an extended path — when the variable is not forced.  With the
empty intervention, `hEval` collapses to factual evaluation.
-/

/-- A path-dependent intervention: the paper's interventional matrix `A`.
`A l j = some a` means variable `W_l`, reached through the path `j` of
descendants (from `W_l` down to the outcome variable), is externally forced
to the value `a`; `A l j = none` means `W_l` is not intervened upon along
this path. -/
def Intervention (val : Fin n → Type*) : Type _ :=
  (l : Fin n) → List (Fin n) → Option (val l)

/-- The empty intervention (no variable is forced anywhere). -/
def Intervention.none (val : Fin n → Type*) : Intervention val :=
  fun _ _ => Option.none

/-- The paper's recursive interventional functional expression
`h^{A}_{W_l}(r, j)`: if the intervention forces `W_l` on the current path,
return the forced value; otherwise evaluate the response function of `W_l`
at the recursively evaluated parents, with the path extended by `l`. -/
def hEval (A : Intervention val) (r : RespAssign G val) (l : Fin n)
    (path : List (Fin n)) : val l :=
  match A l path with
  | some a => a
  | Option.none => r l (fun j => hEval A r j (l :: path))
termination_by l.val
decreasing_by exact G.parents_lt j.2

/-- The defining equation of `hEval`. -/
theorem hEval_eq (A : Intervention val) (r : RespAssign G val) (l : Fin n)
    (path : List (Fin n)) :
    hEval A r l path
      = match A l path with
        | some a => a
        | Option.none => r l (fun j => hEval A r j (l :: path)) := by
  rw [hEval]

/-- With the empty intervention, interventional evaluation is factual
evaluation: `h^∅(r, ·) = g^*(r)`. -/
theorem hEval_none (r : RespAssign G val) (l : Fin n) (path : List (Fin n)) :
    hEval (Intervention.none val) r l path = evalR r l := by
  rw [hEval, evalR]
  show r l (fun j => hEval (Intervention.none val) r j (l :: path))
      = r l (fun j => evalR r j)
  exact congrArg _ (funext fun j => hEval_none r j (l :: path))
termination_by l.val
decreasing_by exact G.parents_lt j.2

/-!
## Atomic queries and their probabilities

An atomic query — Equation (1) of the paper — conjoins finitely many
potential-outcome statements `h^{A}(R, W) = w` with finitely many factual
statements `g_W(R) = w`.  Given the response-function assignment `r`, each
statement is a deterministic yes or no, so the query defines an *event*
`Γ(Q)` in the finite latent space, and its probability under `μ` is simply
the mass of that event.
-/

/-- A potential-outcome statement `h^{A}(R, W_out) = target` appearing in an
atomic query. -/
structure PotTerm (G : CausalDAG n) (val : Fin n → Type*) where
  /-- The outcome variable `W_{i_p}`. -/
  out : Fin n
  /-- The interventional matrix `A_{i_p}`. -/
  A : Intervention val
  /-- The value the potential outcome is required to take. -/
  target : val out

/-- A factual statement `g_{W_out}(R) = target` appearing in an atomic
query. -/
structure FactTerm (val : Fin n → Type*) where
  /-- The factual outcome variable `W_{j_o}`. -/
  out : Fin n
  /-- The value the factual outcome is required to take. -/
  target : val out

/-- An atomic query, Equation (1) of the paper: a conjunction of
potential-outcome statements (indices `𝓟`) and factual statements
(indices `𝓞`). -/
structure AtomicQuery (G : CausalDAG n) (val : Fin n → Type*) where
  /-- The potential-outcome statements. -/
  pot : List (PotTerm G val)
  /-- The factual statements. -/
  fact : List (FactTerm val)

namespace AtomicQuery

variable (Q : AtomicQuery G val)

/-- The event described by an atomic query: all potential-outcome and all
factual statements hold.  The set of response-function assignments
satisfying it is the paper's `Γ(Q)`. -/
def event (r : RespAssign G val) : Prop :=
  (∀ t ∈ Q.pot, hEval t.A r t.out [] = t.target)
    ∧ ∀ t ∈ Q.fact, evalR r t.out = t.target

instance [∀ i, DecidableEq (val i)] : DecidablePred Q.event := fun r => by
  unfold event; infer_instance

variable [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)]

/-- The probability `Q = p{…}` of an atomic query under a joint distribution
`μ` of the response-function variables: `∑_{r ∈ Γ(Q)} p{R = r}`. -/
def prob (μ : RespAssign G val → ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter Q.event, μ r

/-!
## Conditions 5–6: the query lives on the `𝓡`-side

The unknown of the linear program is `q = μR`, the distribution of the
`𝓡`-side response functions only — so the query must not depend on the
`𝓛`-side ones.  The paper guarantees this with two graphical conditions
(outcomes in `𝓡`; intervened `𝓛`-variables childless in `𝓛`, with all
`𝓛 → 𝓡` paths blocked and no factual observations).  Here we take their
semantic content, `OnlyR`, as the hypothesis: the query event depends on a
response-function assignment only through its `𝓡`-restriction.  In the
common all-confounded case where `𝓛` is empty, it holds vacuously.
-/

/-- The semantic content of the paper's Conditions 5–6: the query event is
determined by the `𝓡`-side response-function variables alone.  Condition 5
(outcomes on the `𝓡`-side) and Condition 6 (intervened `𝓛`-variables
childless in `𝓛`, all `𝓛→𝓡` paths blocked by the intervention set, no
factual observations) are the paper's graphical sufficient conditions for
this property. -/
def OnlyR (J : ℕ) : Prop :=
  ∀ r r' : RespAssign G val,
    LR.restrictR (J := J) r = LR.restrictR r' → (Q.event r ↔ Q.event r')

omit [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] in
/-- When `𝓛 = ∅` (`J = 0`), every query is determined by the `𝓡`-side. -/
theorem onlyR_of_J_eq_zero : Q.OnlyR 0 := by
  intro r r' h
  have : r = r' := by
    funext i
    exact congrFun h ⟨i, by omega⟩
  rw [this]

variable [∀ i, Nonempty (val i)] {J : ℕ}

/-- The `𝓡`-side event: `γ ∈ Γ_𝓡(Q)`, i.e. the query holds for some (hence,
under `OnlyR`, any) extension of `γ` to a full response-function
assignment. -/
noncomputable def eventR (γ : LR.RespR G val J) : Prop :=
  Q.event (LR.splice (Classical.arbitrary _) γ)

noncomputable instance : DecidablePred (Q.eventR (J := J)) := fun _ =>
  Classical.propDecidable _

omit [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] in
/-- Under `OnlyR`, the query event of a spliced assignment is its `𝓡`-side
event. -/
theorem event_splice_iff (hQ : Q.OnlyR J) (rl : LR.RespL G val J)
    (γ : LR.RespR G val J) :
    Q.event (LR.splice rl γ) ↔ Q.eventR γ := by
  refine hQ _ _ ?_
  rw [LR.restrictR_splice, LR.restrictR_splice]

/-!
## Proposition 3

Under `OnlyR` the event `Γ(Q)` is a cylinder over its `𝓡`-side shadow
`Γ_𝓡(Q)`, whose indicator is the paper's binary vector `α`.  Summing the
product distribution `μL ⊗ μR` over the cylinder, the `𝓛`-side marginal
integrates out to `∑ μL = 1`, leaving exactly `α ⬝ᵥ μR` — the query
probability is a binary linear functional of `q`.  Linear combinations of
atomic queries then give Corollary 1 by distributing the dot product over
the sum.
-/

/-- The paper's binary vector `α ∈ {0,1}^{ℵ_𝓡}`: the indicator of
`Γ_𝓡(Q)`. -/
noncomputable def alphaR (Q : AtomicQuery G val) (J : ℕ) : LR.RespR G val J → ℝ :=
  fun γ => if Q.eventR γ then 1 else 0

omit [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)] in
theorem alphaR_mem_binary (γ : LR.RespR G val J) :
    Q.alphaR J γ = 0 ∨ Q.alphaR J γ = 1 := by
  rw [alphaR]
  by_cases h : Q.eventR γ
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

/-- **Proposition 3**: an atomic query whose event is determined by the
`𝓡`-side (the semantic content of Conditions 5–6) is a binary linear
combination of the `𝓡`-side response-function probabilities:
`Q = α ⬝ᵥ q`, where `q = μR` and `α` is the indicator of `Γ_𝓡(Q)`.
The proof marginalises out the `𝓛`-side using the independence of the two
sides (Condition 2) and `∑ μL = 1`, exactly as in the paper's supplement. -/
theorem proposition3 (hQ : Q.OnlyR J)
    {μL : LR.RespL G val J → ℝ} (hμL : μL ∈ stdSimplex ℝ (LR.RespL G val J))
    (μR : LR.RespR G val J → ℝ) :
    Q.prob (LR.spliceDist μL μR) = Q.alphaR J ⬝ᵥ μR := by
  calc Q.prob (LR.spliceDist μL μR)
      = ∑ x : LR.RespL G val J × LR.RespR G val J,
          μL x.1 * (if Q.eventR x.2 then μR x.2 else 0) := by
        rw [prob, Finset.sum_filter]
        refine (Fintype.sum_equiv (LR.spliceEquiv (fun i => RespFun G val i) J) _ _ ?_).symm
        rintro ⟨rl, γ⟩
        show μL rl * (if Q.eventR γ then μR γ else 0)
            = if Q.event (LR.splice rl γ)
              then LR.spliceDist μL μR (LR.splice rl γ) else 0
        rw [mul_ite, mul_zero, LR.spliceDist, LR.restrictL_splice, LR.restrictR_splice]
        exact (if_congr (Q.event_splice_iff hQ rl γ) rfl rfl).symm
    _ = (∑ rl, μL rl) * ∑ γ, if Q.eventR γ then μR γ else 0 := by
        rw [Fintype.sum_prod_type]
        exact (Finset.sum_mul_sum Finset.univ Finset.univ μL
          fun γ => if Q.eventR γ then μR γ else 0).symm
    _ = Q.alphaR J ⬝ᵥ μR := by
        rw [hμL.2, one_mul]
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun γ _ => by rw [alphaR, boole_mul]

end AtomicQuery

/-- **Corollary 1**: a real linear combination of atomic queries satisfying
the conditions of Proposition 3 — for instance a causal risk difference —
is again a linear function `α* ⬝ᵥ q` of the `𝓡`-side response-function
probabilities. -/
theorem corollary1 [∀ i, Fintype (val i)] [∀ i, DecidableEq (val i)]
    [∀ i, Nonempty (val i)] {J : ℕ}
    (Qs : List (ℝ × AtomicQuery G val)) (hQs : ∀ cQ ∈ Qs, cQ.2.OnlyR J)
    {μL : LR.RespL G val J → ℝ} (hμL : μL ∈ stdSimplex ℝ (LR.RespL G val J))
    (μR : LR.RespR G val J → ℝ) :
    (Qs.map fun cQ => cQ.1 * cQ.2.prob (LR.spliceDist μL μR)).sum
      = (Qs.map fun cQ => cQ.1 • cQ.2.alphaR J).sum ⬝ᵥ μR := by
  induction Qs with
  | nil => simp
  | cons cQ Qs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      add_dotProduct, cQ.2.proposition3 (hQs cQ List.mem_cons_self) hμL μR,
      ih fun c hc => hQs c (List.mem_cons_of_mem _ hc), smul_dotProduct, smul_eq_mul]

end Query

end CausalOptim
