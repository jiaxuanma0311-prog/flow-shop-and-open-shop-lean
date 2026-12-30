import OrbitPolyBank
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

variable (H0 : SharpFlow.Tests.Ports.Numbered.Provider)

def orbit (dict start word step : W) :=
  look dict start word step.num (tab H0 dict.list.length (2^13))

def visit (b q k : W) :=
  let p := q.snd.snd
  orbit H0 (outside b q.fst.snd.fst) (.pair (.pair q.fst p.fst) p.snd.fst) p.snd.snd k

def probe (b node k : W) :=
  orbit H0 (inside b) node.snd.fst node.snd.snd k

def side (e : W) := e.snd.snd.fst
def line (b e : W) := W.nat ((mapW (edges b) side).list.idxOf (side e))

def levels (b : W) := ids (b.fst.list.length+1)

def sectionOf (b q node : W) :=
  let e := node.fst.fst
  W.pair (line b e) (.pair node.fst.snd
    (.pair (LiftPoly.project b.fst e q.snd.fst) (mapW (levels b) (probe H0 b node))))

def dossier (b q : W) :=
  mapW (levels b) fun k => sectionOf H0 b q (visit H0 b q k)

def run (b window : W) :=
  W.pair (.nat (edges b).list.length) (.pair window (mapW (roster b) (dossier H0 b)))

def cells (b window : W) := Project.program (Project.rebuild (run H0 b window))

variable {b e w : W → W}
theorem line_poly (hb : m.poly b) (he : m.poly e) :
    m.poly (fun s => line (b s) (e s)) := by
  have f : m.poly side := m.left (m.right (m.right m.identity))
  exact m.pos (m.compose he f) (m.map (m.left (m.right hb))
    (m.compose (m.right m.identity) f))

theorem levels_poly (hb : m.poly b) : m.poly (fun s => levels (b s)) := by
  simpa only [levels,ids,Nat.one_mul] using m.tabs (m.left hb) 1 1

variable (gen : Routine m R) (ops : CheckOps m)
include gen ops

theorem visit_poly (hb : m.poly b) (hq : m.poly e) (hk : m.poly w) :
    m.poly (fun s => visit R (b s) (e s) (w s)) := by
  have p := m.right (m.right hq)
  exact look_graph gen ops (outside_poly hb (m.left (m.right (m.left hq))))
    (m.pair (m.pair (m.left hq) (m.left p)) (m.left (m.right p)))
    (m.right (m.right p)) hk

theorem probe_poly (hb : m.poly b) (hn : m.poly e) (hk : m.poly w) :
    m.poly (fun s => probe R (b s) (e s) (w s)) :=
  look_graph gen ops (m.left (m.right (m.right (m.right (m.right hb)))))
    (m.left (m.right hn)) (m.right (m.right hn)) hk

theorem section_poly (hb : m.poly b) (hq : m.poly e) (hn : m.poly w) :
    m.poly (fun s => sectionOf R (b s) (e s) (w s)) :=
  let v := m.left (m.left hn)
  m.pair (line_poly hb v) (m.pair (m.right (m.left hn))
    (m.pair (LiftPoly.project_poly (m.left hb) v (m.left (m.right hq)))
      (map_poly (v:=fun s => probe R (b s) (w s)) (levels_poly hb)
        (probe_poly gen ops (GamePoly.pre hb) (GamePoly.pre hn) (m.right m.identity)))))

theorem dossier_poly (hb : m.poly b) (hq : m.poly e) :
    m.poly (fun s => dossier R (b s) (e s)) :=
  map_poly (v:=fun s k => sectionOf R (b s) (e s) (visit R (b s) (e s) k))
    (levels_poly hb) (section_poly gen ops (GamePoly.pre hb) (GamePoly.pre hq)
      (visit_poly gen ops (GamePoly.pre hb) (GamePoly.pre hq) (m.right m.identity)))

theorem run_poly (hb : m.poly b) (hw : m.poly w) :
    m.poly (fun s => run R (b s) (w s)) :=
  m.pair (m.len (m.left (m.right hb))) (m.pair hw (map_poly (v:=fun s => dossier R (b s))
    (roster_poly hb) (dossier_poly gen ops (GamePoly.pre hb) (m.right m.identity))))

theorem cells_poly (hb : m.poly b) (hw : m.poly w) :
    m.poly (fun s => cells R (b s) (w s)) :=
  m.compose (m.compose (run_poly gen ops hb hw) (Project.rebuild_poly m))
    (Project.program_poly ops)

end SharpFlow.Advice.Eliminate.OrbitPoly
