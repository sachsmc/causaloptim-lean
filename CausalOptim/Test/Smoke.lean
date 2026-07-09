import CausalOptim.SCM.ResponseFunction
import Duality.LinearProgrammingB

/-! Smoke test: dependencies import together; main theorems are axiom-clean. -/

#print axioms CausalOptim.SCM.proposition1
#print axioms CausalOptim.SCM.finite_canonicalPartition
#print axioms CausalOptim.SCM.eval_eq_evalR
#print axioms CausalOptim.RespFun.card
#check @StandardLP.strongDuality
