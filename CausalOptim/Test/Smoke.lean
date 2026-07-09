import CausalOptim.SCM.ResponseFunction
import CausalOptim.LinearRelations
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
#check @StandardLP.strongDuality
