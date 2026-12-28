import LiftPolyTerminal
import RoutePolyGate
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

open FlowShop.Game Wiring
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 9000

def project (p edge seed : W) := Gate.program (gateInput p edge seed)
theorem project_poly {p r seed : W → W} (hp : m.poly p) (hr : m.poly r) (hb : m.poly seed) :
    m.poly (fun s => project (p s) (r s) (seed s)) :=
  m.compose (gateInput_poly hp hr hb) (Gate.program_poly m)

section
variable {E X Y H S Ω : Type} {t : ℕ} [Fact (t+1).Prime]
    [LinearOrder I] [DecidableEq J] {G : FlowShop.Game.Projection E X Y H S}
    {B : G.Encoding (ZMod (t+1)) I J}
    (o : MatrixWork.Order G B Ω) (ei : E → W) (li : X → W) (ri : Y → W)

theorem project_ok (ordered : Gate.Ordered o.tape) (e : E) (u : Seed (ZMod (t+1)) J) :
    project (Project.unary t) (edge o ei li ri e) (Gate.seed o.pins u) =
      codeList (Rows.row (Gate.coordinates o.tape B.o))
        (MatrixWork.cached B.o o.tape o.pins (o.gate (G.left e)) (B.idx e) u) := by
  rw [project,gateInput_ok,Gate.program_eq _ _ ordered]
end

variable {i k a h z : ℕ} {F : Formula} {x v : Bits}
    [Fact (i+2).Prime] (g : Compact F x v k (i+1) a h z)
    (s : Work.Build.Source g.M (2*g.w) a)
    (legal : ∀ y, ∃ l, g.M.game.valid y l)

theorem pin_spec (e : Fin (4*z) → g.M.E) :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    lifted s (numberedPorts g s.state) e =
      MatrixWork.readPin (finish g s.state).wires.wires (numberedPorts g s.state) e := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  funext j
  rcases j with (_|⟨_,_|_⟩) <;> rfl

theorem ordered :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    letI := s.eqI
    letI := tapeOrder g s.state
    Gate.Ordered (showOrder g s.state s.masks legal).tape := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  letI := tapeOrder g s.state
  intro x y
  have h (dec : DecidableEq (finish g s.state).Tape) :
      x ≤ y ↔ (@Work.Index.rank _ dec (showOrder g s.state s.masks legal).tape x).val ≤
        (@Work.Index.rank _ dec (showOrder g s.state s.masks legal).tape y).val := by
    have he : dec = canonicalDec g s := Subsingleton.elim _ _
    subst dec
    rfl
  exact h (fun a b => LinearOrder.toDecidableEq a b)

theorem ready :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    letI := s.eqI
    letI := tapeOrder g s.state
    letI : DecidableEq (finish g s.state).Tape := fun a b => LinearOrder.toDecidableEq a b
    execute (4*z) (.pair (state s) (ids g.D)) =
      packet (showOrder g s.state s.masks legal) (edgeID g s) (leftID g s) (rightID g s) := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  letI := tapeOrder g s.state
  exact realized g s legal (fun a b => LinearOrder.toDecidableEq a b)

#print axioms ordered
#print axioms ready
#print axioms project_ok
#print axioms execute_poly

end SharpFlow.Advice.Eliminate.LiftPoly
