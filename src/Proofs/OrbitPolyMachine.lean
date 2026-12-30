import OrbitPolySummary
import GamePolyRequest
namespace SharpFlow.Advice.Eliminate.OrbitPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game FlowShop.Game.Projection Bundle.Apply.Work
open SharpFlow.RoutePoly UniformWork UniformWork.PortPoly
open SharpFlow.Tests (Start Job Family)
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 8200
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {R : SharpFlow.Tests.Ports.Numbered.Provider}


def clock (w : W) := ids (Prime.row w.list.length+1)
def window (p : W) := W.nat (2^PathWork.depth 26 (p.list.length+1))

/-- The clipping threshold is fixed by the request length. It applies
even to erroneous or malformed outputs of the terminal computation. -/
def dimension (a : ℕ) (p frame : W) :=
  ids (min (frame.fst.num^(32*a)) (p.list.length+1))

def lift (a z : ℕ) (p frame : W) :=
  LiftPoly.execute (4*z) (.pair frame.snd (dimension a p frame))

def material (H0 : SharpFlow.Tests.Ports.Numbered.Provider)
    (a h z : ℕ) (w frame : W) :=
  let p := clock w
  cells H0 (prepare p (Cap.cap h z w) (Cap.ids w) (lift a z p frame)) (window p)

theorem clock_poly (ops : CheckOps m) {w : W → W} (hw : m.poly w) :
    m.poly (fun s => clock (w s)) := by
  obtain ⟨r,hr,e⟩ := SafeScan.row_count ops hw
  simpa only [clock,ids,Nat.one_mul,e] using m.tabs hr 1 1

theorem window_poly (ops : CheckOps m) {p : W → W} (hp : m.poly p) :
    m.poly (fun s => window (p s)) := by
  have r := SafeScan.label_poly ops (m.tabs hp 1 1) 26
  simp only [list_seq,List.length_map,List.length_range,Nat.one_mul] at r
  exact r

theorem dimension_poly (ops : CheckOps m) (a : ℕ) {p frame : W → W}
    (hp : m.poly p) (hf : m.poly frame) :
    m.poly (fun s => dimension a (p s) (frame s)) := by
  have num := check_power ops (m.left hf) (m.const (ids (32*a)))
  simp only [val_size] at num
  have out := m.tabs (slice_take (m.tabs hp 1 1) num) 1 0
  simp only [W.num,list_seq,List.length_take,List.length_map,List.length_range,
    one_mul,Nat.add_zero] at out
  exact out

theorem lift_poly (ops : CheckOps m) (a z : ℕ) {p frame : W → W}
    (hp : m.poly p) (hf : m.poly frame) : m.poly (fun s => lift a z (p s) (frame s)) :=
  m.compose (m.pair (m.right hf) (dimension_poly ops a hp hf)) (LiftPoly.execute_poly m (4*z))

theorem material_poly (gen : Routine m R) (ops : CheckOps m) (a h z : ℕ) {w f : W → W}
    (hw : m.poly w) (hf : m.poly f) : m.poly (fun s => material R a h z (w s) (f s)) := by
  have p := clock_poly ops hw
  have packed := lift_poly ops a z p hf
  exact cells_poly gen ops (prepare_poly ops p (m.compose hw (Cap.cap_poly ops h z))
    (m.compose hw (Cap.ids_poly ops)) packed) (window_poly ops p)

def assemble (f : W → W) (a h z : ℕ) (s : W) :=
  let x := s.fst.fst
  let w := s.fst.snd.fst
  let p := ids ((clock x).list.length+1)
  GamePoly.Loop.program f a h z (.pair p (seq (x.list ++ w.list)))

theorem assemble_poly (ops : CheckOps m) {f : W → W} (hf : m.poly f)
    (a h z : ℕ) : m.poly (assemble f a h z) := by
  have s := m.left m.identity
  have x := m.left s
  have w := m.left (m.right s)
  have p := m.tabs (clock_poly ops x) 1 1
  simp only [Nat.one_mul] at p
  have app := m.compose (m.pair p (m.cat x w)) (GamePoly.Loop.program_poly ops hf a h z)
  exact app

def program (H0 : SharpFlow.Tests.Ports.Numbered.Provider)
    (f : W → W) (a h z : ℕ) (s : W) :=
  material H0 a h z s.fst.fst (assemble f a h z s)

theorem program_poly (ops : CheckOps m) (gen : Routine m R)
    {f : W → W} (hf : m.poly f) (a h z : ℕ) : m.poly (program R f a h z) :=
  material_poly gen ops a h z (m.left (m.left m.identity)) (assemble_poly ops hf a h z)

end SharpFlow.Advice.Eliminate.OrbitPoly
