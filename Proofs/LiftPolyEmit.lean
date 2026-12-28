import LiftPolyTable
namespace SharpFlow.Advice.Eliminate.LiftPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work LocalWires
open GamePoly GamePoly.Slots SharpFlow.RoutePoly
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6400
variable {D : Class} {m : Native D} {n d : ℕ}
variable {A B I J : Type}


open FlowShop.Game
set_option maxHeartbeats 2500000

def execute (n : ℕ) (s : W) := out n s.fst s.snd
theorem execute_poly (m : Native D) (n : ℕ) : m.poly (execute n) :=
  out_poly n (m.left m.identity) (m.right m.identity)

section
variable {E X Y H S Ω : Type} {t : ℕ} [Fact (t+1).Prime]
    [DecidableEq I] {G : FlowShop.Game.Projection E X Y H S}
    {B : G.Encoding (ZMod (t+1)) I J}
    (o : MatrixWork.Order G B Ω) (ei : E → W) (li : X → W) (ri : Y → W)

/-- A row includes the three endpoint identifiers and all data of
the lifted circuit needed by the linearized projection computation. -/
def edge (e : E) :=
  bundle (ei e) (ri (G.right e)) (li (G.left e)) (Gate.ident o.tape B.o)
    (Gate.table o.tape (o.gate (G.left e)))
    (Gate.tab o.pins (fun j => Gate.ident o.tape (B.idx e j)))

def packet :=
  W.pair (ids o.tape.items.length) (.pair (ids o.pins.items.length)
    (seq (o.edges.items.map (edge o ei li ri))))

def gateInput (size r seed : W) :=
  let z := r.snd.snd.snd
  W.pair size (.pair z.fst (.pair z.snd.fst (.pair z.snd.snd seed)))

theorem gateInput_ok (e : E) (u : Seed (ZMod (t+1)) J) :
    gateInput (Project.unary t) (edge o ei li ri e) (Gate.seed o.pins u) =
    Gate.data t B.o o.tape o.pins (o.gate (G.left e)) (B.idx e) u := rfl

theorem gateInput_poly {size r seed : W → W}
    (hs : m.poly size) (hr : m.poly r) (hb : m.poly seed) :
    m.poly (fun s => gateInput (size s) (r s) (seed s)) :=
  let z := m.right (m.right (m.right hr))
  m.pair hs (m.pair (m.left z)
    (m.pair (m.left (m.right z)) (m.pair (m.right (m.right z)) hb)))
end

end SharpFlow.Advice.Eliminate.LiftPoly
