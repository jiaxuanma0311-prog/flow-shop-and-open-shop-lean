import OrbitPolyEntry
import OrbitPolyLegal
import PathPolyFinish
import UniformWorkResume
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
set_option maxHeartbeats 440000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 9200

variable {p : Parameters} {a z i k L : ℕ} {F : Formula} {x v : Bits}
    [Fact (i+2).Prime] (H0 : SharpFlow.Tests.Ports.Numbered.Provider)


def gates (f : W → W) (a h z : ℕ) (s : W) :=
  guard s.fst.fst (assemble f a h z s)

theorem gates_poly (ops : CheckOps m) {f : W → W} (hf : m.poly f) (a h z : ℕ) :
    m.poly (gates f a h z) :=
  guard_poly ops (m.left (m.left m.identity)) (assemble_poly ops hf a h z)

variable {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)
    {f : W → W} (step : GamePoly.Loop.UpdateExact H0 Q f ok)

theorem guard_ok (r : Work.Build.Result H0 U F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length) :
    guard (bits (F.input x v k)) (GamePoly.Loop.frame r.source) = EndGame.wires r := by
  letI := r.source.eqI
  change W.pair (bits (F.input x v k))
    (.pair (.nat ((clock (bits (F.input x v k))).list.length+1))
      (.pair (ids r.source.state.I.items.length)
        (.pair (unary (ids r.source.state.I.items.length)
          (GamePoly.Slots.addr r.source.state.I r.source.state.P.net.o))
          (gateList (ids r.source.state.I.items.length)
            (GamePoly.state r.source).snd.snd.snd.snd)))) = _
  rw [gateList_ok,unary_ok,clock,val_size,bits_length,←prime]
  rfl

include step in
theorem exact_gates :
    GateData H0 Q ds ok hz L (gates f a (overhead a p.A) z) := by
  intro b
  letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
  have k := assembled H0 Q ds ok hz step b
  exact (congrArg (guard (bits b.raw)) k).trans (guard_ok H0 (b.game H0 Q ds ok hz) b.valid.eq)

open Traversal SharpFlow.Tests.Ports.Numbered
variable {approx : Quote.Dense → Quote.Rational.Answer}

include step in
theorem paid_program (ops : CheckOps m) (gen : Routine m H0)
    (hf : m.poly f) (alg : RationalProgram m approx) (pos : Positive approx) (d L : ℕ) :
    ∃ prog, m.poly prog ∧ ∀ x, prog (bits x) =
      W.bit (paidAction H0 Q ds ok hz d L (Quote.Rational.solver approx) x).1 := by
  obtain ⟨tab,htab,tabEq⟩ := PathPoly.from_prepared (L:=L) ops gen Q ds ok hz
  obtain ⟨charge,hcharge,spec⟩ := price_program ops alg pos d
  have hn := gates_poly ops hf a (overhead a p.A) z
  have hc := program_poly ops gen hf a (overhead a p.A) z
  have go := m.compose (m.pair m.identity htab) (finish_poly ops hn hc hcharge)
  refine PartialRun.resume_program H0 Q ds ok hz ops go ?_
  intro b _
  rw [tabEq]
  exact reaches H0 Q ds ok hz spec (exact_gates H0 Q ds ok hz step)
    (exact_cells H0 Q ds ok hz step) b

#print axioms exact_gates
#print axioms exact_cells
#print axioms paid_program

end SharpFlow.Advice.Eliminate.OrbitPoly
