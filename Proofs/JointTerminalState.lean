import JointUnpack
import GapGameWorkBuildMask
import GapGameWorkBuildQuery

namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection Bundle Bundle.Apply
open Traversal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 6000

def gates {I : Type} {N : FlowShop.Game.Projection.Net I} (m : Work.Build.Mask N) : MatrixWork.Gates I where
  bit _ := true
  band i j k := @decide _ (m.band i j k)
  bnot i j := @decide _ (m.bnot i j)
  copy i j := @decide _ (m.copy i j)
  one i := @decide _ (m.one i)
  zero i := @decide _ (m.zero i)

theorem gates_correct {I : Type} {N : FlowShop.Game.Projection.Net I} (m : Work.Build.Mask N) :
    (gates m).Correct N.circuit := by
  constructor <;> intros <;> simp only [gates,FlowShop.Game.Projection.Net.circuit,decide_eq_true_eq]

variable {i k a h z : ℕ} {F : Eliminate.Formula} {x v : Bits}
    [Fact (i+2).Prime] (g : Eliminate.Compact F x v k (i+1) a h z)
    (s : Work.State g.M (2*g.w) a)

def terminal : g.M.BooleanSize (2*g.w) a where
  I := s.P.I
  J := s.P.J
  net := s.P.net
  tape := by
    apply s.P.tape.trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by have := g.scale; omega) (by omega)
  index := s.P.index.trans (Nat.pow_le_pow_right (by have := g.scale;omega) (by omega))

def finish : Eliminate.Compact F x v k (i+1) a h z :=
  {g with wires := (terminal g s).verifier (i+2)}

variable [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y] [DecidableEq s.P.I]
    (m : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)

def numberedPorts : g.M.game.Ports (finish g s).D :=
  MatrixWork.numbered (finish g s) s.order.E

def tapeOrder : LinearOrder (finish g s).Tape := by
  letI : DecidableEq (finish g s).wires.I := inferInstanceAs (DecidableEq s.P.I)
  exact MatrixWork.orderTape (finish g s) s.I

def showOrder :
    letI := tapeOrder g s
    MatrixWork.Order (finish g s).game ((finish g s).enc (numberedPorts g s) legal)
      (PathWork.ID 26 (i+2)) := by
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).wires.I := inferInstanceAs (DecidableEq s.P.I)
  letI := tapeOrder g s
  exact MatrixWork.readyOrder (finish g s) s.order.E s.I s.J
    (fun y => gates (m y)) (fun y => gates_correct (m y)) legal (Work.Index.fin _)

end
end SharpFlow.Advice.Eliminate.Wiring
