import T1.Complete
import T2.Main
import JobShop.Main
import T4.Final

-- The paper's main statements. Read the types for all explicit inputs.
set_option maxRecDepth 6000
set_option maxHeartbeats 0
#check FinalT1.theorem1
#print axioms FinalT1.theorem1
#check FinalT1.corollary1
#print axioms FinalT1.corollary1
#check FinalT1.complete
#print axioms FinalT1.complete

-- Theorem 2 and Corollary 2 use one family of instances.
#check FinalT2.paperStatement
#print axioms FinalT2.paperStatement

-- Theorem 3 takes the uniform execution condition as an input.
#check JS.theorem3
#print axioms JS.theorem3

-- Theorem 4 separates the exact scheduling gap and the complexity consequence.
#check FinalT4.theorem4
#print axioms FinalT4.theorem4
#check FinalT4.theorem4_full
#print axioms FinalT4.theorem4_full
