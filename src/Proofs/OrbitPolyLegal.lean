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
open SharpFlow.Tests.Ports.Numbered
open GamePoly.Slots (addr get get_poly addr_eq get_tab)
open GamePoly (pre)

def unary (t x : W) := seq (t.list.take x.num)
def sample (mask t r : W) :=
  let x := r.fst
  let y := r.snd.fst
  let z := r.snd.snd
  W.pair (.pair (unary t x) (.pair (unary t y) (unary t z)))
    (seq [.bit true,get (get (get mask.fst x) y) z,get (get mask.snd.fst x) y,
      get (get mask.snd.snd.fst x) y,get mask.snd.snd.snd.fst x,get mask.snd.snd.snd.snd x])

def gateList (t masks : W) :=
  mapW masks (fun g => mapW (cross t (cross t t)) (sample g t))

def guard (x frame : W) :=
  let s := frame.snd
  let ts := s.fst.snd.snd.snd.snd.fst
  W.pair x (.pair (.nat ((clock x).list.length+1))
    (.pair ts (.pair (unary ts s.snd.fst) (gateList ts s.snd.snd.snd.snd))))

theorem sample_poly {g t r : W → W} (hg : m.poly g) (ht : m.poly t) (hr : m.poly r) :
    m.poly (fun w => sample (g w) (t w) (r w)) := by
  have x := m.left hr
  have y := m.left (m.right hr)
  have z := m.right (m.right hr)
  have a := m.right hg
  have b := m.right a
  have c := m.right b
  have band := get_poly (get_poly (get_poly (m.left hg) x) y) z
  have neg := get_poly (get_poly (m.left a) x) y
  have copy := get_poly (get_poly (m.left b) x) y
  have one := get_poly (m.left c) x
  have zero := get_poly (m.right c) x
  exact m.pair (m.pair (slice_take ht x) (m.pair (slice_take ht y) (slice_take ht z)))
    (m.pair (m.const (.bit true)) (m.pair band (m.pair neg (m.pair copy
      (m.pair one (m.pair zero (m.const .nil)))))))

theorem gateList_poly {t g : W → W} (ht : m.poly t) (hg : m.poly g) :
    m.poly (fun s => gateList (t s) (g s)) :=
  map_poly (v:=fun s mask => mapW (cross (t s) (cross (t s) (t s))) (sample mask (t s))) hg
    (map_poly (v:=fun w => sample w.snd (t w.fst)) (pre (cross_poly ht (cross_poly ht ht)))
      (sample_poly (pre (m.right m.identity)) (pre (pre ht)) (m.right m.identity)))

theorem guard_poly (ops : CheckOps m) {x f : W → W} (hx : m.poly x) (hf : m.poly f) :
    m.poly (fun w => guard (x w) (f w)) := by
  have r := m.right hf
  have t := m.left (m.right (m.right (m.right (m.right (m.left r)))))
  have masks := m.right (m.right (m.right (m.right r)))
  exact m.pair hx (m.pair (m.add (m.len (clock_poly ops hx)) (m.const (.nat 1)))
    (m.pair t (m.pair (slice_take t (m.left (m.right r))) (gateList_poly t masks))))

theorem unary_ok {I : Type} [DecidableEq I] (a : Index I) (j : I) :
    unary (ids a.items.length) (addr a j) = Legal.addr (a.rank j).val := by
  simp only [unary,ids,addr,GamePoly.idx,W.num,list_seq,← List.map_take,List.take_range,
    Nat.min_eq_left (a.rank j).isLt.le,Legal.addr]

variable {M : Bundle} {T b : ℕ} (s : Work.Build.Source M T b)

theorem sample_ok (x : M.X) (r : s.state.P.I × s.state.P.I × s.state.P.I) :
    letI := s.eqI
    sample (GamePoly.gateTable s.state.I (s.masks x)) (ids s.state.I.items.length)
      (.pair (addr s.state.I r.1) (.pair (addr s.state.I r.2.1) (addr s.state.I r.2.2))) =
      Legal.record s.state.I (LocalLegal.capture (Wiring.gates (s.masks x)) r) := by
  letI := s.eqI
  simp only [sample,GamePoly.gateTable,
    show ∀ x y : W, (x.pair y).snd = y from fun _ _ => rfl,
    show ∀ x y : W, (x.pair y).fst = x from fun _ _ => rfl,get_tab,unary_ok]
  rfl

theorem gateList_ok :
    letI := s.eqI
    gateList (ids s.state.I.items.length) (GamePoly.state s).snd.snd.snd.snd =
      GamePoly.tab s.state.order.X (fun x => GamePoly.tab (LocalLegal.triples s.state.I)
        (fun r => Legal.record s.state.I (LocalLegal.capture (Wiring.gates (s.masks x)) r))) := by
  letI := s.eqI
  unfold gateList
  refine LiftPoly.mapped _ (fun x => GamePoly.gateTable s.state.I (s.masks x)) _ _ ?_
  intro x
  have same : ids s.state.I.items.length = GamePoly.tab s.state.I (addr s.state.I) :=
    GamePoly.Slots.ids_addr _
  rw [same]
  change mapW (GamePoly.Slots.cross _ (GamePoly.Slots.cross _ _)) _ = _
  rw [GamePoly.Slots.cross_tab,GamePoly.Slots.cross_tab,← same]
  exact LiftPoly.mapped _ _ _ _ (sample_ok s x)

end SharpFlow.Advice.Eliminate.OrbitPoly
