import UniformWorkLegalScan
import JointStage

namespace SharpFlow.Advice.Eliminate.UniformWork
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply
open Traversal
set_option maxHeartbeats 1400000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D} {p : Parameters}
    {i k a z : ℕ} {F : Formula} {x v : Bits} [Fact (i+2).Prime]
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq s.P.I]
    (masks : ∀ y, Work.Build.Mask (s.P.net.net y))

/-- The input for the local check uses the original SAT request as
    clock and the exact same ordering and gate bits as the matrix stage. -/
noncomputable def legalInput : W :=
  Legal.encode (bits (F.input x v k)) (i+2) s.order.X s.I s.P.net.o
    (fun y => Wiring.gates (masks y))

theorem admit_eval (prime : i = Prime.row (F.input x v k).length) :
    Legal.program 36 (legalInput (p:=p) g s masks) =
      W.bit (Wiring.admitLeft (p:=p) g s masks).1 := by
  have h := LocalLegal.count_candidates (Wiring.finish g s) s.I
    (show i+1+1 = Prime.row (F.input x v k).length + 2 by omega)
  apply Legal.program_eq
  simp only [bits,codeList_read,List.length_map]
  exact h

/-- This program is fixed independently of the formula, graph, field,
    wire order and vertex count. -/
theorem admit_program (ops : CheckOps m) : m.poly (Legal.program 36) :=
  Legal.program_poly ops 36

#print axioms admit_eval
#print axioms admit_program
end SharpFlow.Advice.Eliminate.UniformWork

