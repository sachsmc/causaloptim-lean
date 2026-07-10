/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael C. Sachs, Claude
-/
import CausalOptim.Bounds

/-!
# Worked example: confounded exposure and outcome (Section 6.1)

The paper's first worked example: a ternary exposure `X` and a binary
outcome `Y` with `X → Y`, confounded by an unmeasured common cause.  All
observed variables are confounded, so the left-hand side is empty
(`J = 0`) and the `𝓡`-side response-function distribution `q` is the joint
distribution of `(R_X, R_Y)` — `3 · 2³ = 24` parameters.

The causal contrasts of interest are the risk differences
`p{Y(X = x₁) = 1} − p{Y(X = x₂) = 1}`.  Section 6.1 reports the tight
bounds

  `p{X = x₁, Y = 1} + p{X = x₂, Y = 0} − 1`
  `≤ p{Y(X = x₁) = 1} − p{Y(X = x₂) = 1} ≤`
  `1 − p{X = x₁, Y = 0} − p{X = x₂, Y = 1}`.

This file instantiates the general framework on this model and proves that
these closed-form expressions are *exactly* the linear-programming optima
of Proposition 4:

* `lowerBound_eq` / `upperBound_eq`: the LP bounds equal the published
  symbolic expressions, for every observed distribution `p` and every pair
  `x₁ ≠ x₂` (the paper's three contrasts are the instances
  `(x₁, x₂) ∈ {(1,0), (2,0), (2,1)}`).  The `≥`/`≤` halves are weak-duality
  certificates (`cert_lower`, `cert_upper`); the attainment halves exhibit
  an explicit feasible response-function distribution (`qLow`).
* `riskDifference_bounds`: the paper-facing statement — in any causal model
  compatible with the DAG, the risk difference lies between the two
  expressions evaluated at the model's observed joint distribution.
-/

open scoped Matrix

namespace CausalOptim

namespace Example

/-! ## The model: `X` ternary (index 0), `Y` binary (index 1), `X → Y` -/

/-- Number of values of each variable: `|ν(X)| = 3`, `|ν(Y)| = 2`. -/
def nv : Fin 2 → ℕ := fun i => if i.val = 0 then 3 else 2

/-- Value types: `ν(X) = Fin 3`, `ν(Y) = Fin 2`. -/
abbrev eVal : Fin 2 → Type := fun i => Fin (nv i)

instance (i : Fin 2) : NeZero (nv i) := ⟨by unfold nv; split <;> omega⟩

instance (i : Fin 2) : Nonempty (eVal i) := ⟨0⟩

/-- The DAG `X → Y` (the confounder is unmeasured and does not appear;
worst-case confounding is expressed by the joint distribution of the
response-function variables). -/
def G2 : CausalDAG 2 where
  parents := fun i => if i.val = 0 then ∅ else {0}
  parents_lt := by decide

/-- `X` has no parents. -/
theorem not_mem_parents0 (j : Fin 2) : j ∉ G2.parents 0 := by
  simp [G2]

/-- The only parent of `Y` is `X`. -/
theorem mem_parents1 {j : Fin 2} (hj : j ∈ G2.parents 1) : j = 0 := by
  simpa [G2] using hj

/-- The unique (empty) parent assignment of `X`. -/
def paEmpty : PaAssign G2 eVal 0 := fun j => absurd j.2 (not_mem_parents0 j.1)

theorem paAssign0_eq (pa : PaAssign G2 eVal 0) : pa = paEmpty :=
  funext fun j => absurd j.2 (not_mem_parents0 j.1)

/-- The parent index of `Y` pointing at `X`. -/
def pa0 : {j : Fin 2 // j ∈ G2.parents 1} := ⟨0, by simp [G2]⟩

/-- The parent assignment of `Y` recording `X = x`. -/
def paX (x : eVal 0) : PaAssign G2 eVal 1 :=
  fun j => Fin.cast (congrArg nv (mem_parents1 j.2).symm) x

/-! ## The `𝓡`-side (`J = 0`): everything is on the right-hand side -/

/-- The index of `X` on the `𝓡`-side. -/
def i0R : LR.RIdx 2 0 := ⟨0, Nat.not_lt_zero _⟩

/-- The index of `Y` on the `𝓡`-side. -/
def i1R : LR.RIdx 2 0 := ⟨1, Nat.not_lt_zero _⟩

/-- The `X`-value produced by a response-function assignment `γ`. -/
def obsX (γ : LR.RespR G2 eVal 0) : eVal 0 := γ i0R paEmpty

/-- The `Y`-value produced by a response-function assignment `γ`. -/
def obsY (γ : LR.RespR G2 eVal 0) : eVal 1 := γ i1R (paX (obsX γ))

theorem gEval_i0 (wL : LR.LAssign eVal 0) (γ : LR.RespR G2 eVal 0) :
    LR.gEval wL γ i0R = obsX γ := by
  rw [LR.gEval]
  show γ i0R _ = γ i0R paEmpty
  exact congrArg _ (paAssign0_eq _)

theorem gEval_i1 (wL : LR.LAssign eVal 0) (γ : LR.RespR G2 eVal 0) :
    LR.gEval wL γ i1R = obsY γ := by
  rw [LR.gEval]
  show γ i1R _ = γ i1R (paX (obsX γ))
  congr 1
  funext j
  obtain ⟨j, hj⟩ := j
  have h0 : j = 0 := mem_parents1 hj
  subst h0
  show LR.gEval wL γ i0R = paX (obsX γ) ⟨0, hj⟩
  rw [gEval_i0]
  exact Fin.ext rfl

/-! ## The queries `p{Y(X = a) = 1}` -/

/-- The intervention `do(X := a)` (on every path). -/
def doX (a : eVal 0) : Query.Intervention eVal := fun l _ =>
  match l with
  | 0 => some a
  | 1 => none

/-- The atomic query `p{Y(X = a) = 1}`. -/
def Qy (a : eVal 0) : Query.AtomicQuery G2 eVal where
  pot := [{ out := 1, A := doX a, target := 1 }]
  fact := []

theorem hEval_doX (a : eVal 0) (r : RespAssign G2 eVal) :
    Query.hEval (doX a) r 1 [] = r 1 (paX a) := by
  rw [Query.hEval]
  show r 1 (fun j => Query.hEval (doX a) r j [1]) = r 1 (paX a)
  congr 1
  funext j
  obtain ⟨j, hj⟩ := j
  have h0 : j = 0 := mem_parents1 hj
  subst h0
  rw [Query.hEval]
  exact Fin.ext rfl

theorem event_Qy (a : eVal 0) (r : RespAssign G2 eVal) :
    (Qy a).event r ↔ r 1 (paX a) = 1 := by
  unfold Query.AtomicQuery.event Qy
  simp [hEval_doX]

theorem eventR_Qy (a : eVal 0) (γ : LR.RespR G2 eVal 0) :
    (Qy a).eventR (J := 0) γ ↔ γ i1R (paX a) = 1 := by
  unfold Query.AtomicQuery.eventR
  rw [event_Qy]
  exact Iff.rfl

theorem alphaR_Qy (a : eVal 0) (γ : LR.RespR G2 eVal 0) :
    (Qy a).alphaR 0 γ = if γ i1R (paX a) = 1 then 1 else 0 := by
  unfold Query.AtomicQuery.alphaR
  exact if_congr (eventR_Qy a γ) rfl rfl

/-- The risk-difference coefficient vector
`α = α_{p{Y(X=x₁)=1}} − α_{p{Y(X=x₂)=1}}` (Corollary 1). -/
noncomputable def rdVec (x1 x2 : eVal 0) : LR.RespR G2 eVal 0 → ℝ :=
  fun γ => (Qy x1).alphaR 0 γ - (Qy x2).alphaR 0 γ

theorem rdVec_apply (x1 x2 : eVal 0) (γ : LR.RespR G2 eVal 0) :
    rdVec x1 x2 γ = (if γ i1R (paX x1) = 1 then (1 : ℝ) else 0)
      - (if γ i1R (paX x2) = 1 then 1 else 0) := by
  unfold rdVec
  rw [alphaR_Qy, alphaR_Qy]

/-! ## Observed outcomes -/

instance : Subsingleton (LR.LAssign eVal 0) :=
  ⟨fun _ _ => funext fun i => absurd i.2 (Nat.not_lt_zero _)⟩

instance : Subsingleton (LR.RespL G2 eVal 0) :=
  ⟨fun _ _ => funext fun i => absurd i.2 (Nat.not_lt_zero _)⟩

/-- The trivial `𝓛`-side assignment. -/
def wL0 : LR.LAssign eVal 0 := fun i => absurd i.2 (Nat.not_lt_zero _)

/-- The `𝓡`-side assignment `(X = x, Y = y)`. -/
def wXY (x : eVal 0) (y : eVal 1) : LR.RAssign eVal 0 := fun i =>
  if h : (i : Fin 2).val = 0 then Fin.cast (by simp [nv, h]) x
  else Fin.cast (by simp [nv, h]) y

@[simp] theorem wXY_i0 (x : eVal 0) (y : eVal 1) : wXY x y i0R = x := rfl

@[simp] theorem wXY_i1 (x : eVal 0) (y : eVal 1) : wXY x y i1R = y := rfl

/-- Two `𝓡`-side assignments agreeing at `X` and `Y` are equal. -/
theorem rAssign_ext {w w' : LR.RAssign eVal 0} (h0 : w i0R = w' i0R)
    (h1 : w i1R = w' i1R) : w = w' := by
  funext i
  obtain ⟨i, hi⟩ := i
  have hlt : i.val < 2 := i.isLt
  have : i.val = 0 ∨ i.val = 1 := by omega
  rcases this with h | h
  · have : i = (0 : Fin 2) := Fin.ext h
    subst this
    exact h0
  · have : i = (1 : Fin 2) := Fin.ext h
    subst this
    exact h1

/-- The observed outcome `b = (X = x, Y = y)`. -/
def obsB (x : eVal 0) (y : eVal 1) : LR.LAssign eVal 0 × LR.RAssign eVal 0 :=
  (wL0, wXY x y)

theorem obsB_eq_iff (x : eVal 0) (y : eVal 1)
    (b : LR.LAssign eVal 0 × LR.RAssign eVal 0) :
    obsB x y = b ↔ x = b.2 i0R ∧ y = b.2 i1R := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    refine Prod.ext (Subsingleton.elim _ _) (rAssign_ext ?_ ?_)
    · exact h0
    · exact h1

theorem obsB_bijective :
    Function.Bijective (fun xy : eVal 0 × eVal 1 => obsB xy.1 xy.2) := by
  decide

/-- Reindex a sum over observed outcomes by `(x, y)`. -/
theorem sum_obsB (F : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ) :
    ∑ x, ∑ y, F (obsB x y) = ∑ b, F b :=
  (Fintype.sum_prod_type (f := fun xy : eVal 0 × eVal 1 => F (obsB xy.1 xy.2))).symm.trans
    (Fintype.sum_bijective _ obsB_bijective _ F fun _ => rfl)

theorem sum_obsB_ite (p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ)
    (b0 : LR.LAssign eVal 0 × LR.RAssign eVal 0) :
    ∑ x, ∑ y, p (obsB x y) * (if obsB x y = b0 then (1 : ℝ) else 0) = p b0 := by
  rw [sum_obsB (fun b => p b * if b = b0 then 1 else 0)]
  have h : ∀ b, p b * (if b = b0 then (1 : ℝ) else 0) = if b = b0 then p b else 0 :=
    fun b => by by_cases hb : b = b0 <;> simp [hb]
  simp only [h]
  rw [Finset.sum_ite_eq' Finset.univ b0 p, if_pos (Finset.mem_univ _)]

/-! ## The matrix `P` on this model -/

theorem pMat_apply (b : LR.LAssign eVal 0 × LR.RAssign eVal 0)
    (γ : LR.RespR G2 eVal 0) :
    LR.pMat b γ = if obsX γ = b.2 i0R ∧ obsY γ = b.2 i1R then 1 else 0 := by
  unfold LR.pMat
  by_cases h : (LR.gEval b.1 γ : LR.RAssign eVal 0) = b.2
  · rw [if_pos h, if_pos ⟨by rw [← h]; exact (gEval_i0 _ _).symm,
      by rw [← h]; exact (gEval_i1 _ _).symm⟩]
  · rw [if_neg h, if_neg fun ⟨h0, h1⟩ =>
      h (rAssign_ext ((gEval_i0 _ _).trans h0) ((gEval_i1 _ _).trans h1))]

/-! ## Explicit response-function assignments -/

/-- The constant response function of `X`. -/
def rX (x : eVal 0) : RespFun G2 eVal 0 := fun _ => x

/-- The response function of `Y` given by a table `ν(X) → ν(Y)`. -/
def rY (t : eVal 0 → eVal 1) : RespFun G2 eVal 1 := fun pa => t (pa pa0)

/-- The response-function assignment with `X`-table `x` and `Y`-table `t`. -/
def mkγ (x : eVal 0) (t : eVal 0 → eVal 1) : LR.RespR G2 eVal 0 := fun i =>
  match (i : Fin 2) with
  | 0 => rX x
  | 1 => rY t

@[simp] theorem obsX_mkγ (x : eVal 0) (t : eVal 0 → eVal 1) :
    obsX (mkγ x t) = x := rfl

@[simp] theorem mkγ_i1R (x : eVal 0) (t : eVal 0 → eVal 1)
    (pa : PaAssign G2 eVal 1) : mkγ x t i1R pa = t (pa pa0) := rfl

@[simp] theorem obsY_mkγ (x : eVal 0) (t : eVal 0 → eVal 1) :
    obsY (mkγ x t) = t x := rfl

theorem pMat_mkγ (b : LR.LAssign eVal 0 × LR.RAssign eVal 0) (x : eVal 0)
    (t : eVal 0 → eVal 1) :
    LR.pMat b (mkγ x t) = if obsB x (t x) = b then 1 else 0 := by
  rw [pMat_apply, obsX_mkγ, obsY_mkγ]
  exact if_congr (obsB_eq_iff x (t x) b).symm rfl rfl

theorem rdVec_mkγ (x1 x2 x : eVal 0) (t : eVal 0 → eVal 1) :
    rdVec x1 x2 (mkγ x t)
      = (if t x1 = 1 then (1 : ℝ) else 0) - (if t x2 = 1 then 1 else 0) := by
  rw [rdVec_apply]
  rfl

/-! ## Point-mass distributions -/

/-- A weighted sum of point masses on response-function assignments. -/
noncomputable def ptMass (c : eVal 0 → eVal 1 → ℝ)
    (γc : eVal 0 → eVal 1 → LR.RespR G2 eVal 0) : LR.RespR G2 eVal 0 → ℝ :=
  fun γ => ∑ x, ∑ y, c x y * (if γ = γc x y then 1 else 0)

theorem sum_mul_ptMass (c : eVal 0 → eVal 1 → ℝ)
    (γc : eVal 0 → eVal 1 → LR.RespR G2 eVal 0) (g : LR.RespR G2 eVal 0 → ℝ) :
    ∑ γ, g γ * ptMass c γc γ = ∑ x, ∑ y, c x y * g (γc x y) := by
  unfold ptMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ γ, g γ * (c x y * if γ = γc x y then (1 : ℝ) else 0)
      = ∑ γ, if γ = γc x y then g γ * c x y else 0 :=
        Finset.sum_congr rfl fun γ _ => by by_cases h : γ = γc x y <;> simp [h]
    _ = g (γc x y) * c x y := by
        rw [Finset.sum_ite_eq' Finset.univ (γc x y) fun γ => g γ * c x y,
          if_pos (Finset.mem_univ _)]
    _ = c x y * g (γc x y) := mul_comm _ _

theorem sum_ptMass (c : eVal 0 → eVal 1 → ℝ)
    (γc : eVal 0 → eVal 1 → LR.RespR G2 eVal 0) :
    ∑ γ, ptMass c γc γ = ∑ x, ∑ y, c x y := by
  have h := sum_mul_ptMass c γc fun _ => 1
  simpa using h

/-! ## The linear program: no extra constraints (`κ = Empty`) -/

/-- No extra linear constraints in this example. -/
def B0 : Matrix Empty (LR.RespR G2 eVal 0) ℝ := Matrix.of fun e _ => e.elim

/-- Empty right-hand side of the extra constraints. -/
def d0 : Empty → ℝ := fun e => e.elim

/-- Empty dual multiplier. -/
def u0 : Empty → ℝ := fun e => e.elim

/-! ## The attaining distribution for the lower bound -/

/-- The `Y`-response table of the stratum `(X = x, Y = y)` in the
lower-bound-attaining model: reproduce the observation at `X = x`, and
otherwise make `Y(x₁)` as small and `Y(x₂)` as large as possible. -/
def tLow (x1 x2 x : eVal 0) (y : eVal 1) : eVal 0 → eVal 1 := fun v =>
  if v = x then y else if v = x1 then 0 else if v = x2 then 1 else 0

@[simp] theorem tLow_self (x1 x2 x : eVal 0) (y : eVal 1) :
    tLow x1 x2 x y x = y := if_pos rfl

/-- The response-function distribution attaining the lower bound: each
observed stratum `(x, y)` carries its probability on the single
response-function assignment `mkγ x (tLow x1 x2 x y)`. -/
noncomputable def qLow (x1 x2 : eVal 0)
    (p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ) : LR.RespR G2 eVal 0 → ℝ :=
  ptMass (fun x y => p (obsB x y)) (fun x y => mkγ x (tLow x1 x2 x y))

theorem qLow_mem_stdSimplex (x1 x2 : eVal 0)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ} (hp : p ∈ stdSimplex ℝ _) :
    qLow x1 x2 p ∈ stdSimplex ℝ (LR.RespR G2 eVal 0) := by
  unfold qLow
  constructor
  · intro γ
    unfold ptMass
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    exact mul_nonneg (hp.1 _) (by split <;> norm_num)
  · rw [sum_ptMass, sum_obsB p]
    exact hp.2

theorem mulVec_qLow (x1 x2 : eVal 0)
    (p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ) :
    LR.pMat *ᵥ qLow x1 x2 p = p := by
  funext b
  show ∑ γ, LR.pMat b γ * qLow x1 x2 p γ = p b
  unfold qLow
  rw [sum_mul_ptMass _ _ fun γ => LR.pMat b γ]
  have h : ∀ x y, p (obsB x y) * LR.pMat b (mkγ x (tLow x1 x2 x y))
      = p (obsB x y) * (if obsB x y = b then (1 : ℝ) else 0) := fun x y => by
    rw [pMat_mkγ, tLow_self]
  simp only [h]
  exact sum_obsB_ite p b

theorem qLow_feasible (x1 x2 : eVal 0)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ} (hp : p ∈ stdSimplex ℝ _) :
    qLow x1 x2 p ∈ Bound.feasibleSet p B0 d0 :=
  ⟨qLow_mem_stdSimplex x1 x2 hp, mulVec_qLow x1 x2 p, fun e => e.elim⟩

/-- On a Fin 2 target: `y ≠ 1` and `y = 0` coincide. -/
theorem eVal1_cases (y : eVal 1) : y = 0 ∨ y = 1 := by
  have hy : y.val < 2 := y.isLt
  have : y.val = 0 ∨ y.val = 1 := by omega
  rcases this with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- Componentwise characterisation of equality of observed outcomes. -/
theorem obsB_inj (x x' : eVal 0) (y y' : eVal 1) :
    obsB x y = obsB x' y' ↔ x = x' ∧ y = y' := by
  rw [obsB_eq_iff]
  exact Iff.rfl

/-- The value of the risk-difference vector on the lower-bound point
masses. -/
theorem rdVec_tLow (x1 x2 : eVal 0) (hne : x1 ≠ x2) (x : eVal 0) (y : eVal 1) :
    rdVec x1 x2 (mkγ x (tLow x1 x2 x y))
      = (if obsB x y = obsB x1 1 then (1 : ℝ) else 0)
        + (if obsB x y = obsB x2 0 then 1 else 0) - 1 := by
  have ht1 : tLow x1 x2 x y x1 = if x1 = x then y else 0 := by
    unfold tLow
    by_cases h : x1 = x <;> simp [h]
  have ht2 : tLow x1 x2 x y x2 = if x2 = x then y else 1 := by
    unfold tLow
    by_cases h : x2 = x <;> simp [h, hne.symm]
  rw [rdVec_mkγ, ht1, ht2, if_congr (obsB_inj x x1 y 1) rfl rfl,
    if_congr (obsB_inj x x2 y 0) rfl rfl]
  by_cases hx1 : x1 = x
  · have hx2 : ¬ x2 = x := fun h => hne (hx1.trans h.symm)
    rw [if_pos hx1, if_neg hx2, if_pos (rfl : (1 : eVal 1) = 1),
      if_neg (fun h : x = x2 ∧ y = 0 => hx2 h.1.symm)]
    rcases eVal1_cases y with hy | hy
    · rw [if_neg (fun h : y = 1 => absurd (hy.symm.trans h) (by decide)),
        if_neg (fun h : x = x1 ∧ y = 1 => absurd (hy.symm.trans h.2) (by decide))]
      norm_num
    · rw [if_pos hy, if_pos ⟨hx1.symm, hy⟩]
      norm_num
  · have h1 : ¬ (x = x1 ∧ y = 1) := fun h => hx1 h.1.symm
    rw [if_neg hx1, if_neg h1, if_neg (by decide : ¬ (0 : eVal 1) = 1)]
    by_cases hx2 : x2 = x
    · rw [if_pos hx2]
      rcases eVal1_cases y with hy | hy
      · rw [if_neg (fun h : y = 1 => absurd (hy.symm.trans h) (by decide)),
          if_pos ⟨hx2.symm, hy⟩]
        norm_num
      · rw [if_pos hy,
          if_neg (fun h : x = x2 ∧ y = 0 => absurd (hy.symm.trans h.2) (by decide))]
        norm_num
    · rw [if_neg hx2, if_pos (rfl : (1 : eVal 1) = 1),
        if_neg (fun h : x = x2 ∧ y = 0 => hx2 h.1.symm)]
      norm_num

theorem dot_qLow (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ} (hp : p ∈ stdSimplex ℝ _) :
    rdVec x1 x2 ⬝ᵥ qLow x1 x2 p = p (obsB x1 1) + p (obsB x2 0) - 1 := by
  show ∑ γ, rdVec x1 x2 γ * qLow x1 x2 p γ = _
  unfold qLow
  rw [sum_mul_ptMass _ _ (rdVec x1 x2)]
  have hterm : ∀ x y, p (obsB x y) * rdVec x1 x2 (mkγ x (tLow x1 x2 x y))
      = p (obsB x y) * (if obsB x y = obsB x1 1 then (1 : ℝ) else 0)
        + p (obsB x y) * (if obsB x y = obsB x2 0 then 1 else 0)
        - p (obsB x y) := fun x y => by
    rw [rdVec_tLow x1 x2 hne x y]
    ring
  simp only [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_obsB_ite p (obsB x1 1), sum_obsB_ite p (obsB x2 0), sum_obsB p, hp.2]

/-! ## The weak-duality certificate for the lower bound -/

/-- The dual vector certifying the lower bound: the indicator of the two
observed outcomes `(x₁, 1)` and `(x₂, 0)`. -/
def yLow (x1 x2 : eVal 0) : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ :=
  fun b => (if b = obsB x1 1 then 1 else 0) + (if b = obsB x2 0 then 1 else 0)

theorem vecMul_u0 (γ : LR.RespR G2 eVal 0) : (u0 ᵥ* B0) γ = 0 := by
  show ∑ e : Empty, u0 e * B0 e γ = 0
  exact Finset.sum_eq_zero fun e _ => e.elim

theorem dot_u0_d0 : u0 ⬝ᵥ d0 = 0 := by
  show ∑ e : Empty, u0 e * d0 e = 0
  exact Finset.sum_eq_zero fun e _ => e.elim

theorem vecMul_yLow (x1 x2 : eVal 0) (γ : LR.RespR G2 eVal 0) :
    (yLow x1 x2 ᵥ* LR.pMat) γ
      = LR.pMat (obsB x1 1) γ + LR.pMat (obsB x2 0) γ := by
  show ∑ b, yLow x1 x2 b * LR.pMat b γ = _
  unfold yLow
  simp only [add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (obsB x1 1) fun b => LR.pMat b γ,
    Finset.sum_ite_eq' Finset.univ (obsB x2 0) fun b => LR.pMat b γ,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

theorem dot_yLow (x1 x2 : eVal 0)
    (p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ) :
    yLow x1 x2 ⬝ᵥ p = p (obsB x1 1) + p (obsB x2 0) := by
  show ∑ b, yLow x1 x2 b * p b = _
  unfold yLow
  simp only [add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (obsB x1 1) p,
    Finset.sum_ite_eq' Finset.univ (obsB x2 0) p,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

/-- The pointwise dual-feasibility inequality of the lower-bound
certificate. -/
theorem cert_pointwise (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    (γ : LR.RespR G2 eVal 0) :
    LR.pMat (obsB x1 1) γ + LR.pMat (obsB x2 0) γ - 1 ≤ rdVec x1 x2 γ := by
  rw [pMat_apply, pMat_apply, rdVec_apply]
  simp only [obsB, wXY_i0, wXY_i1]
  by_cases h1 : obsX γ = x1 ∧ obsY γ = 1
  · rw [if_pos h1, if_neg fun h2 : obsX γ = x2 ∧ obsY γ = 0 =>
      hne (h1.1.symm.trans h2.1)]
    have hq1 : γ i1R (paX x1) = 1 := by
      rw [← h1.1]
      exact h1.2
    rw [if_pos hq1]
    split_ifs <;> norm_num
  · by_cases h2 : obsX γ = x2 ∧ obsY γ = 0
    · rw [if_neg h1, if_pos h2]
      have hq2 : γ i1R (paX x2) ≠ 1 := by
        rw [← h2.1]
        show obsY γ ≠ 1
        rw [h2.2]
        decide
      rw [if_neg hq2]
      split_ifs <;> norm_num
    · rw [if_neg h1, if_neg h2]
      split_ifs <;> norm_num

theorem hcert_low (x1 x2 : eVal 0) (hne : x1 ≠ x2) :
    yLow x1 x2 ᵥ* LR.pMat + Function.const _ (-1 : ℝ) + u0 ᵥ* B0
      ≤ rdVec x1 x2 := by
  intro γ
  simp only [Pi.add_apply, Function.const_apply, vecMul_yLow, vecMul_u0]
  have := cert_pointwise x1 x2 hne γ
  linarith

/-- **Lower-bound validity**, `q`-level: the paper's lower bound holds for
every feasible response-function distribution. -/
theorem cert_lower (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ}
    {q : LR.RespR G2 eVal 0 → ℝ} (hq : q ∈ Bound.feasibleSet p B0 d0) :
    p (obsB x1 1) + p (obsB x2 0) - 1 ≤ rdVec x1 x2 ⬝ᵥ q := by
  have h := Bound.dual_certificate_le (yLow x1 x2) (-1) u0
    (fun e => e.elim) (hcert_low x1 x2 hne) hq
  rw [dot_yLow, dot_u0_d0] at h
  linarith

/-- The risk-difference vectors of the two orderings are negatives of each
other; this yields the upper bound by symmetry. -/
theorem rdVec_swap (x1 x2 : eVal 0) : rdVec x2 x1 = -rdVec x1 x2 := by
  funext γ
  unfold rdVec
  simp [neg_sub]

/-- **Upper-bound validity**, `q`-level. -/
theorem cert_upper (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ}
    {q : LR.RespR G2 eVal 0 → ℝ} (hq : q ∈ Bound.feasibleSet p B0 d0) :
    rdVec x1 x2 ⬝ᵥ q ≤ 1 - p (obsB x1 0) - p (obsB x2 1) := by
  have h := cert_lower x2 x1 hne.symm hq
  rw [rdVec_swap, neg_dotProduct] at h
  linarith

/-! ## The main theorems: the LP optima are the published expressions -/

/-- **Section 6.1, lower bound**: the LP lower bound of Proposition 4 equals
the paper's symbolic expression `p{X=x₁, Y=1} + p{X=x₂, Y=0} − 1`, for every
observed distribution `p` and every contrast `x₁ ≠ x₂`. -/
theorem lowerBound_eq (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ} (hp : p ∈ stdSimplex ℝ _) :
    Bound.lowerBound (rdVec x1 x2) p B0 d0
      = p (obsB x1 1) + p (obsB x2 0) - 1 := by
  apply le_antisymm
  · rw [← dot_qLow x1 x2 hne hp]
    exact Bound.lowerBound_le (qLow_feasible x1 x2 hp)
  · unfold Bound.lowerBound
    refine le_csInf ⟨_, Set.mem_image_of_mem _ (qLow_feasible x1 x2 hp)⟩ ?_
    rintro v ⟨q, hq, rfl⟩
    exact cert_lower x1 x2 hne hq

/-- **Section 6.1, upper bound**: the LP upper bound equals
`1 − p{X=x₁, Y=0} − p{X=x₂, Y=1}`. -/
theorem upperBound_eq (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    {p : LR.LAssign eVal 0 × LR.RAssign eVal 0 → ℝ} (hp : p ∈ stdSimplex ℝ _) :
    Bound.upperBound (rdVec x1 x2) p B0 d0
      = 1 - p (obsB x1 0) - p (obsB x2 1) := by
  apply le_antisymm
  · unfold Bound.upperBound
    refine csSup_le ⟨_, Set.mem_image_of_mem _ (qLow_feasible x1 x2 hp)⟩ ?_
    rintro v ⟨q, hq, rfl⟩
    exact cert_upper x1 x2 hne hq
  · have hdot : rdVec x1 x2 ⬝ᵥ qLow x2 x1 p
        = 1 - p (obsB x1 0) - p (obsB x2 1) := by
      have h := dot_qLow x2 x1 hne.symm hp
      rw [rdVec_swap, neg_dotProduct] at h
      linarith
    rw [← hdot]
    exact Bound.le_upperBound (α := rdVec x1 x2) (qLow_feasible x2 x1 hp)

/-! ## The paper-facing statement -/

/-- The full observed assignment `(X = x, Y = y)`. -/
def wFull (x : eVal 0) (y : eVal 1) : FullAssign eVal := fun i =>
  match i with
  | 0 => x
  | 1 => y

theorem splice_wXY (x : eVal 0) (y : eVal 1) :
    LR.splice wL0 (wXY x y) = wFull x y := by
  funext i
  have hlt : i.val < 2 := i.isLt
  have : i.val = 0 ∨ i.val = 1 := by omega
  rcases this with h | h
  · have hi : i = (0 : Fin 2) := Fin.ext h
    subst hi
    rfl
  · have hi : i = (1 : Fin 2) := Fin.ext h
    subst hi
    rfl

theorem obsL_one {μL : LR.RespL G2 eVal 0 → ℝ}
    (hμL : μL ∈ stdSimplex ℝ (LR.RespL G2 eVal 0)) (wL : LR.LAssign eVal 0) :
    LR.obsL μL wL = 1 := by
  unfold LR.obsL pushforward
  rw [Finset.filter_true_of_mem fun rL _ => Subsingleton.elim _ _]
  exact hμL.2

theorem obs_wFull {μL : LR.RespL G2 eVal 0 → ℝ} {μR : LR.RespR G2 eVal 0 → ℝ}
    (hμL : μL ∈ stdSimplex ℝ (LR.RespL G2 eVal 0)) (x : eVal 0) (y : eVal 1) :
    LR.obs (LR.spliceDist μL μR) (wFull x y) = (LR.pMat *ᵥ μR) (obsB x y) := by
  rw [← splice_wXY]
  show LR.obs _ (LR.splice (obsB x y).1 (obsB x y).2) = _
  rw [LR.obs_spliceDist_eq_mulVec μL μR (obsB x y)]
  show ∑ γ, LR.pStarMat μL (obsB x y) γ * μR γ = ∑ γ, LR.pMat (obsB x y) γ * μR γ
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold LR.pStarMat
  rw [obsL_one hμL, one_mul]

/-- The unique `𝓛`-side response-function assignment. -/
def rL0 : LR.RespL G2 eVal 0 := fun i => absurd i.2 (Nat.not_lt_zero _)

/-- Proposition 3 instantiated on the queries `p{Y(X = a) = 1}`.

Passing `hμL` to `proposition3` directly triggers a heartbeat-exhausting
defeq check between two `Fintype (LR.RespL G2 eVal 0)` instance derivations
inside `stdSimplex`; rebuilding the membership componentwise — the sum
condition via the instance-polymorphic `Fintype.sum_subsingleton` — avoids
the mismatch. -/
theorem prob_Qy (a : eVal 0) {μL : LR.RespL G2 eVal 0 → ℝ}
    (hμL : μL ∈ stdSimplex ℝ (LR.RespL G2 eVal 0))
    (μR : LR.RespR G2 eVal 0 → ℝ) :
    (Qy a).prob (LR.spliceDist μL μR) = (Qy a).alphaR 0 ⬝ᵥ μR := by
  have hone : μL rL0 = 1 := by
    rw [← Fintype.sum_subsingleton μL rL0]
    exact hμL.2
  exact (Qy a).proposition3 ((Qy a).onlyR_of_J_eq_zero)
    ⟨hμL.1, by rw [Fintype.sum_subsingleton μL rL0]; exact hone⟩ μR

/-- The risk-difference coefficient vector is the difference of the two
query indicator vectors. -/
theorem rdVec_eq_sub_alphaR (x1 x2 : eVal 0) :
    rdVec x1 x2 = (Qy x1).alphaR 0 - (Qy x2).alphaR 0 :=
  funext fun _ => rfl

/-- **Section 6.1 of the paper**: in any causal model compatible with the
confounded `X → Y` DAG (any joint response-function distribution with
independent sides — here the `𝓛`-side is empty), the risk difference
`p{Y(X=x₁)=1} − p{Y(X=x₂)=1}` lies between the paper's closed-form bounds
evaluated at the model's own observed distribution.  By `lowerBound_eq` and
`upperBound_eq` these bounds are moreover *attained* by compatible models,
hence tight. -/
theorem riskDifference_bounds (x1 x2 : eVal 0) (hne : x1 ≠ x2)
    {μL : LR.RespL G2 eVal 0 → ℝ} {μR : LR.RespR G2 eVal 0 → ℝ}
    (hμL : μL ∈ stdSimplex ℝ (LR.RespL G2 eVal 0))
    (hμR : μR ∈ stdSimplex ℝ (LR.RespR G2 eVal 0)) :
    LR.obs (LR.spliceDist μL μR) (wFull x1 1)
        + LR.obs (LR.spliceDist μL μR) (wFull x2 0) - 1
      ≤ (Qy x1).prob (LR.spliceDist μL μR) - (Qy x2).prob (LR.spliceDist μL μR)
    ∧ (Qy x1).prob (LR.spliceDist μL μR) - (Qy x2).prob (LR.spliceDist μL μR)
      ≤ 1 - LR.obs (LR.spliceDist μL μR) (wFull x1 0)
          - LR.obs (LR.spliceDist μL μR) (wFull x2 1) := by
  have hdiff : (Qy x1).prob (LR.spliceDist μL μR)
      - (Qy x2).prob (LR.spliceDist μL μR) = rdVec x1 x2 ⬝ᵥ μR := by
    rw [prob_Qy x1 hμL μR, prob_Qy x2 hμL μR, ← sub_dotProduct,
      rdVec_eq_sub_alphaR]
  have hfeas : μR ∈ Bound.feasibleSet (LR.pMat *ᵥ μR) B0 d0 :=
    ⟨hμR, rfl, fun e => e.elim⟩
  constructor
  · rw [obs_wFull hμL, obs_wFull hμL, hdiff]
    exact cert_lower x1 x2 hne hfeas
  · rw [obs_wFull hμL, obs_wFull hμL, hdiff]
    exact cert_upper x1 x2 hne hfeas

end Example

end CausalOptim
