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
# CausalOptim

A Lean 4 formalization of the main results of

> M. C. Sachs, G. Jonzon, A. Sjölander, E. E. Gabriel,
> *A General Method for Deriving Tight Symbolic Bounds on Causal Effects*,
> Journal of Computational and Graphical Statistics 32:2 (2023) 567–576.
-/
