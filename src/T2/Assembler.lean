import T2.SchedEntries
import OrbitPolyEntry

/- Vary the seed length and position count independently of any legacy generator.
The first field is an explicit list of seed identifiers, followed by the number
of positions and the path table. -/
namespace FinalT2.Flexible
open SharpFlow.RoutePoly SharpFlow.Advice.Eliminate.OrbitPoly
open SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring UniformWork
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 8600
set_option exponentiation.threshold 6000


variable {D : Class} {M : Native D} {N c : ℕ}
def cap (h z c : ℕ) (w : W) := Project.unary ((w.list.length+2)^(4*Compact.exponent h z c))

theorem cap_poly (ops : CheckOps M) (h z c : ℕ) : M.poly (cap h z c) := by
  let k := 4*Compact.exponent h z c
  have power := check_power ops (M.add (M.len M.identity) (M.const (.nat 2)))
    (M.const (Project.unary k))
  simp only [Project.unary_len,W.num] at power
  exact check_range ops M.identity power (CheckWork.Small.par.pow k)
    (fun w => Nat.pow_le_pow_left (Nat.add_le_add_right w.len_bound 2) _)

def produce (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (a h z c : ℕ) (w frame paths : W) :=
  let t := clock w
  let fields := cells H (prepare t (cap h z c w) paths.fst (lift a z t frame)) paths.snd.fst
  CellScan.program (.pair paths.snd.snd fields)

theorem produce_poly {H : SharpFlow.Tests.Ports.Numbered.Provider}
    (ops : CheckOps M) (ports : Routine M H)
    (a h z c : ℕ) {w f u : W → W} (hw : M.poly w) (hf : M.poly f) (hu : M.poly u) :
    M.poly (fun s => produce H a h z c (w s) (f s) (u s)) := by
  have t := clock_poly ops hw
  have packed := lift_poly ops a z t hf
  have fields := cells_poly ports ops
    (prepare_poly ops t (M.compose hw (cap_poly ops h z c)) (M.left hu) packed)
    (M.left (M.right hu))
  exact M.compose (M.pair (M.right (M.right hu)) fields) (CellScan.program_poly ops)

def pathWord (N positions : ℕ) (tab : MatrixWork.PathTable) :=
  W.pair (ids N) (.pair (.nat positions) (encPaths tab))

variable {p : Parameters} {i k a z d : ℕ} {F : Formula} {x v : Bits}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {U : Work.Provider p}
    [Fact (i+2).Prime]
    (r : Work.Build.Result H U F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

def exponent (p : Parameters) (a z c : ℕ) :=
  Compact.exponent (overhead a p.A) z c + 4

section
variable {E X Y A S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
    {G : FlowShop.Game.Projection E X Y A S}
    {B : G.Encoding (ZMod (t+1)) I J}
    (o : MatrixWork.Order G B Ω)
def resize (n : ℕ) : MatrixWork.Order G B (Fin n) :=
  { o with seeds := Work.Index.fin n }
theorem resize_packet [DecidableEq I] (n : ℕ) (ei : E → W) (li : X → W) (ri : Y → W) :
    LiftPoly.packet (resize o n) ei li ri = LiftPoly.packet o ei li ri := rfl
end

section
variable {E X Y A S I J : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J]
  {G : FlowShop.Game.Projection E X Y A S} {B : G.Encoding (ZMod (t+1)) I J}
  (o : MatrixWork.Order G B (Fin N)) (ei : E → W) (li : X → W) (ri : Y → W)
  [DecidableEq X] [DecidableEq E] [DecidableEq Y]
  [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [NeZero N]
theorem emit_order (H0 : SharpFlow.Tests.Ports.Numbered.Provider)
    (u : Tests.Family (t+1) (Fin N)) (he : Function.Injective ei)
    (hl : Function.Injective li) (hr : Function.Injective ri) (ordered : Gate.Ordered o.tape)
    {h : ℕ} (w frame : W) (tab : MatrixWork.PathTable)
    (index : t = Prime.row w.list.length + 1)
    (seeds : ids N = entries o.seeds val)
    (packed : lift a z (clock w) frame = LiftPoly.packet o ei li ri)
    (budget : (o.build H0 u).count ≤ (w.list.length+2)^(4*Compact.exponent h z c)) :
    produce H0 a h z c w frame (pathWord N u.size tab) =
      CellScan.program (.pair (encPaths tab) (sourceCells (o.build H0 u))) := by
  let bound := cap h z c w
  have fits : (o.build H0 u).count ≤ bound.list.length := by
    unfold bound cap
    rw [Project.unary_len]
    exact budget
  have factors := Cap.factors (o.build H0 u)
  have p0 : clock w = ids t := by rw [clock,index]
  have b1 : prepare (clock w) bound (ids N) (lift a z (clock w) frame) =
      book o ei li ri := by
    rw [packed,p0,seeds]
    exact prepare_eq o ei li ri ordered bound (factors.1.trans fits)
      (factors.2.1.trans fits) (factors.2.2.trans fits)
  change CellScan.program (.pair (encPaths tab) (cells H0 (prepare (clock w) bound (ids N)
    (lift a z (clock w) frame)) (.nat u.size))) = _
  rw [b1]
  exact congrArg (fun v => CellScan.program (.pair (encPaths tab) v))
    (cells_ok o ei li ri H0 u he hl hr ordered)
end

section
variable (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.Build.Source g.M (2*g.w) a) (legal : ∀ y, ∃ l, g.M.game.valid y l)
theorem lift_resized (w : W) (index : i = Prime.row w.list.length) (N : ℕ) :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    letI := s.eqI
    letI := tapeOrder g s.state
    letI : DecidableEq (finish g s.state).Tape := fun a b => LinearOrder.toDecidableEq a b
    lift a z (clock w) (GamePoly.Loop.frame s) =
      LiftPoly.packet (resize (showOrder g s.state s.masks legal) N)
        (LiftPoly.edgeID g s) (LiftPoly.leftID g s) (LiftPoly.rightID g s) := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  letI := tapeOrder g s.state
  letI : DecidableEq (finish g s.state).Tape := fun a b => LinearOrder.toDecidableEq a b
  rw [lift,dimension_ok g s w index]
  exact (LiftPoly.ready g s legal).trans (resize_packet _ N _ _ _).symm
end

#print axioms lift_resized
#print axioms emit_order
end
end FinalT2.Flexible
