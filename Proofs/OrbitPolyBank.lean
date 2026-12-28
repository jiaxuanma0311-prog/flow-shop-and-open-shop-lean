import PortPolyVector
import RoutePolyCap
import LiftPolyMain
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


/-- The four ordered lists enumerate initial messages, affine seeds,
inner vertices and port words. The outside list is made per right vertex. -/
def bank (p edges messages starts inside steps : W) :=
  W.pair p (.pair edges (.pair messages (.pair starts (.pair inside steps))))

def prepare (p cap labels packet : W) :=
  let edges := packet.snd.snd
  let pivot := edges.fst.snd.snd.snd.fst
  let coords := (Gate.spine packet.fst pivot).snd
  let starts := seedList p coords cap
  bank p edges (seedList p packet.snd.fst cap) starts (cross starts labels)
    (strings (ids (2^13)) cap.list.length p.list.length)

def edges (b : W) := b.snd.fst
def messages (b : W) := b.snd.snd.fst
def starts (b : W) := b.snd.snd.snd.fst
def inside (b : W) := b.snd.snd.snd.snd.fst
def steps (b : W) := b.snd.snd.snd.snd.snd
def outside (b right : W) :=
  cross (cross (same (edges b) right) (starts b)) (cross (inside b) (steps b))
def roster (b : W) :=
  cross (edges b) (cross (messages b) (cross (starts b) (cross
    (cross (inside b) (steps b)) (steps b))))

theorem prepare_poly (ops : CheckOps m) {p cap labels packet : W → W}
    (hp : m.poly p) (hc : m.poly cap) (hl : m.poly labels) (hq : m.poly packet) :
    m.poly (fun w => prepare (p w) (cap w) (labels w) (packet w)) := by
  have e := m.right (m.right hq)
  have j := m.left (m.right hq)
  have a := m.left (m.right (m.right (m.right (m.left e))))
  have s := seed_poly ops hp (m.right (Gate.spine_poly (m.left hq) a)) hc
  exact m.pair hp (m.pair e (m.pair (seed_poly ops hp j hc)
    (m.pair s (m.pair (cross_poly s hl) (strings_poly ops (m.const (ids (2^13))) hc hp)))))

theorem outside_poly {b y : W → W} (hb : m.poly b) (hy : m.poly y) :
    m.poly (fun w => outside (b w) (y w)) := by
  have c := m.right (m.right (m.right hb))
  exact cross_poly (cross_poly (same_poly (m.left (m.right hb)) hy) (m.left c))
    (cross_poly (m.left (m.right c)) (m.right (m.right c)))

theorem roster_poly {b : W → W} (hb : m.poly b) :
    m.poly (fun w => roster (b w)) := by
  have a := m.right (m.right hb)
  have c := m.right (m.right a)
  exact cross_poly (m.left (m.right hb)) (cross_poly (m.left a)
    (cross_poly (m.left (m.right a)) (cross_poly (cross_poly (m.left c) (m.right c)) (m.right c))))

variable {E X Y H S I J : Type} {t N : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J]
  {G : FlowShop.Game.Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  (o : MatrixWork.Order G B (Fin N)) (ei : E → W) (li : X → W) (ri : Y → W)


def internal := both (Gate.seed (t:=t) o.coords) (@val N)
def vertex (y : Y) : MatrixWork.Node G B (Fin N) y → W :=
  both (both (fun e => LiftPoly.edge o ei li ri e.val) (Gate.seed o.coords))
    (both (internal o) turns)

def book := bank (ids t) (entries o.edges (LiftPoly.edge o ei li ri))
  (entries (MatrixWork.seeds (t+1) o.pins) (Gate.seed o.pins))
  (entries o.start (Gate.seed o.coords)) (entries o.inside (internal o))
  (entries (MatrixWork.words (Index.fin (2^13)) t) turns)

omit [DecidableEq J] in
theorem internal_inj : Function.Injective (internal o) :=
  both_inj (seed_inj _) val_inj

omit [DecidableEq J] in
theorem vertex_inj (he : Function.Injective ei) (y : Y) :
    Function.Injective (vertex o ei li ri y) :=
  both_inj (both_inj (fun _ _ h => Subtype.ext (he (congrArg W.fst h))) (seed_inj _))
    (both_inj (internal_inj o) turns_inj)

theorem outside_eq [DecidableEq Y] (hr : Function.Injective ri) (y : Y) :
    outside (book o ei li ri) (ri y) = entries (o.outside y) (vertex o ei li ri y) := by
  have u := fibre_eq o.edges G.right (LiftPoly.edge o ei li ri) ri hr (fun _ => rfl) y
  simp only [outside,book,bank,edges,starts,inside,steps,
    show ∀ x y : W, (x.pair y).snd = y from fun _ _ => rfl,
    show ∀ x y : W, (x.pair y).fst = x from fun _ _ => rfl,u,cross_entries]
  rfl

end SharpFlow.Advice.Eliminate.OrbitPoly
