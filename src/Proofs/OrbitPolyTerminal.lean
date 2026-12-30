import OrbitPolyMachine
namespace SharpFlow.Advice.Eliminate.OrbitPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game FlowShop.Game.Projection Bundle.Apply.Work
open SharpFlow.RoutePoly UniformWork UniformWork.PortPoly
open SharpFlow.Tests (Start Job Family)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 8200
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {R : SharpFlow.Tests.Ports.Numbered.Provider}

open FlowShop.Game.Projection.Bundle.Apply
open SharpFlow.Tests.Ports.Numbered (Provider)
open Wiring Literature
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 9200

variable {p : Parameters} {a z i k L : ℕ} {F : Formula} {x v : Bits}
    [Fact (i+2).Prime] (H0 : SharpFlow.Tests.Ports.Numbered.Provider)


variable (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.Build.Source g.M (2*g.w) a) (legal : ∀ y, ∃ l, g.M.game.valid y l)

theorem dimension_ok (w : W) (prime : i = Prime.row w.list.length) :
    dimension a (clock w) (GamePoly.Loop.frame s) = ids g.D := by
  have small := (Nat.le_self_pow (by decide : (16:ℕ) ≠ 0)
    ((2*g.w)^(32*a))).trans g.tiny
  simp only [dimension,clock,GamePoly.Loop.frame,W.fst,W.num,val_size,←prime,
    Nat.min_eq_left small]

theorem terminal (u : Wiring.Paths i) (w : W) (prime : i = Prime.row w.list.length)
    (size : u.size = 2^PathWork.depth 26 (i+2)) :
    letI : DecidableEq g.M.E := s.eqE
    letI : DecidableEq g.M.X := s.eqX
    letI : DecidableEq g.M.Y := s.eqY
    letI := s.eqI
    letI := s.eqJ
    material H0 a (overhead a p.A) z w (GamePoly.Loop.frame s) =
      Terminal.fields (p:=p) H0 g s.state s.masks legal u := by
  letI : DecidableEq g.M.E := s.eqE
  letI : DecidableEq g.M.X := s.eqX
  letI : DecidableEq g.M.Y := s.eqY
  letI := s.eqI
  letI := s.eqJ
  letI : DecidableEq (finish g s.state).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s.state).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s.state).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s.state
  letI : DecidableEq (finish g s.state).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.state.P.J ⊕ Fin (finish g s.state).D × s.state.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s.state).M.X) := MatrixWork.eqFn (Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s.state).M.Y) := MatrixWork.eqFn (Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s.state).M.E) := MatrixWork.eqFn (Index.fin _)
  letI : DecidableEq (finish g s.state).Tape := fun a b => LinearOrder.toDecidableEq a b
  let o := showOrder g s.state s.masks legal
  let edge := LiftPoly.edgeID g s
  let left := LiftPoly.leftID g s
  let right := LiftPoly.rightID g s
  let bound := Cap.cap (overhead a p.A) z w
  have covers := Cap.terminal (p:=p) H0 g s.state s.masks legal u w prime
  have ordered := LiftPoly.ordered g s legal
  have win : window (clock w) = .nat u.size := by
    simp only [window,clock,val_size,←prime,size]
  have ids_ok : Cap.ids w = entries o.seeds val := by
    rw [Cap.ids,←prime]
    exact ids_eq _
  have a1 : lift a z (clock w) (GamePoly.Loop.frame s) =
      LiftPoly.packet o edge left right := by
    rw [lift,dimension_ok g s w prime]
    exact LiftPoly.ready g s legal
  have p0 : clock w = ids (i+1) := by rw [clock,←prime]
  have b1 : prepare (clock w) bound (Cap.ids w) (lift a z (clock w) (GamePoly.Loop.frame s)) =
      book o edge left right := by
    rw [a1,p0,ids_ok]
    exact prepare_eq o edge left right ordered bound covers.2.1 covers.2.2.1 covers.2.2.2
  change cells H0 (prepare (clock w) bound (Cap.ids w) (lift a z (clock w)
    (GamePoly.Loop.frame s))) (window (clock w)) = sourceCells (o.build H0 u)
  rw [b1,win]
  exact cells_ok o edge left right H0 u (LiftPoly.edgeID_inj g s) (LiftPoly.leftID_inj g s)
    (LiftPoly.rightID_inj g s) ordered

#print axioms terminal
end SharpFlow.Advice.Eliminate.OrbitPoly
