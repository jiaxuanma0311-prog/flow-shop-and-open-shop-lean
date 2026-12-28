import JointAssembled
import RouteMatchingLegal
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : Work.Provider p)
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
    [DecidableEq s.P.I] [DecidableEq s.P.J]
    (m : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)


def admitLeft :=
  LocalLegal.run (i+2) s.order.X s.I s.P.net.o (fun y => gates (m y))

omit [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y] [DecidableEq s.P.J] in
theorem left_ok (prime : i = Prime.row (F.input x v k).length) :
    ((admitLeft g s m).1 = true ↔ ∀ y, ∃ l, g.M.game.valid y l) ∧
      (admitLeft g s m).2 ≤ ((F.input x v k).length+2)^LocalLegal.computeDegree (overhead a p.A) := by
  letI : DecidableEq (finish g s).wires.I := inferInstanceAs (DecidableEq s.P.I)
  exact LocalLegal.certified (finish g s) s.order.X s.I (fun y => gates (m y))
    (fun y => gates_correct (m y)) (by omega)

abbrev Paths (i : ℕ) := Tests.Family (i+2) (PathWork.ID 26 (i+2))

def onFamily (f : Paths i) (d : ℕ) (A : Algorithm) : Bool × ℕ :=
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)

  let o := showOrder g s m legal
  let table := o.build H f
  (table.data.query table.describes.valid 1 d A,table.fee + o.graphs H)

theorem onFamily_correct (prime : i = Prime.row (F.input x v k).length)
    (f : Paths i) (fd : 1 ≤ d)
    (paths : ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : Guarantees A j L 1 (Closing.FromSAT.Den p a z d)) :
    (onFamily H g s m legal f d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)

  have eq : i+1+1 = Prime.row (F.input x v k).length+2 := by omega
  have hit := MatrixWork.uniform (cutoff:=0) (finish g s) (numberedPorts g s)
    legal (showOrder g s m legal) H f (cardinal i) eq large threshold
    (by decide : 0 < 1) fd paths quality
  exact hit.1.correct

def stage (prime : i = Prime.row (F.input x v k).length)
    (f : Paths i) (d : ℕ) (A : Algorithm) : Bool × ℕ :=
  let a := admitLeft g s m
  if ok : a.1 = true then
    let c := onFamily H g s m ((left_ok g s m prime).1.mp ok) f d A
    (c.1,a.2+c.2)
  else (false,a.2)

theorem stage_correct (prime : i = Prime.row (F.input x v k).length)
    (f : Paths i) (fd : 1 ≤ d)
    (paths : ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : Guarantees A j L 1 (Closing.FromSAT.Den p a z d)) :
    (stage H g s m prime f d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  unfold stage
  dsimp only
  split
  · exact onFamily_correct H g s m _ prime f fd paths large threshold quality
  · rename_i no
    have bad := mt (left_ok g s m prime).1.mpr no
    exact ((g.illegal (cutoff:=0) bad).reply).correct

end
end SharpFlow.Advice.Eliminate.Wiring
