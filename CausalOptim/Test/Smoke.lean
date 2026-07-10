import CausalOptim.SCM.ResponseFunction
import CausalOptim.LinearRelations
import CausalOptim.Queries
import CausalOptim.Bounds
import CausalOptim.Examples.ConfoundedTernary
import Duality.LinearProgrammingB

/-! Smoke test: dependencies import together; main theorems are axiom-clean. -/

#print axioms CausalOptim.SCM.proposition1
#print axioms CausalOptim.SCM.finite_canonicalPartition
#print axioms CausalOptim.SCM.eval_eq_evalR
#print axioms CausalOptim.RespFun.card
#print axioms CausalOptim.LR.obs_spliceDist_eq_mulVec
#print axioms CausalOptim.LR.condObs_eq_mulVec
#print axioms CausalOptim.LR.lamMat_mul_pMat
#print axioms CausalOptim.LR.isUnit_lamMat
#print axioms CausalOptim.LR.condObs_realizable
#print axioms CausalOptim.Query.AtomicQuery.proposition3
#print axioms CausalOptim.Query.corollary1
#print axioms CausalOptim.Query.hEval_none
#print axioms CausalOptim.Bound.isCompact_feasibleSet
#print axioms CausalOptim.Bound.proposition4_valid
#print axioms CausalOptim.Bound.proposition4_tight
#print axioms CausalOptim.Bound.dual_certificate_le_lowerBound
#print axioms CausalOptim.Bound.upperBound_le_dual_certificate
#print axioms CausalOptim.Example.lowerBound_eq
#print axioms CausalOptim.Example.upperBound_eq
#print axioms CausalOptim.Example.riskDifference_bounds
#check @StandardLP.strongDuality
