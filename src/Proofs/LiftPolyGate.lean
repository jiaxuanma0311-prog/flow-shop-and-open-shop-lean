import LiftPolyWords
import RoutePolyGateData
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


/-- An active coordinate is a local wire in a specific repetition.
Recording that repetition separately avoids enumerating guessed gates. -/
def active (z : W) : Bool := !decide (z = .nil) && decide (z.snd.fst = .nil)
def belongs (z x : W) : Bool := active x && decide (z.fst = x.fst)
def gateAt (s v z : W) := get s.snd.snd.snd.snd (get v z.fst)

def unary (k : ℕ) (s v z : W) :=
  let t := (gateAt s v z).snd.snd.snd
  let b := if k = 0 then true else if k = 1 then
    (get t.fst z.snd.snd).ok || decide (z.snd.snd = s.snd.fst)
    else (get t.snd z.snd.snd).ok
  W.bit (active z && b)

def binary (k : Bool) (s v z x : W) :=
  let t := (gateAt s v z).snd
  let b := if k then t.fst else t.snd.fst
  W.bit (active z && belongs z x && (get (get b z.snd.snd) x.snd.snd).ok)

def ternary (s v z x y : W) :=
  let t := (gateAt s v z).fst
  W.bit (active z && belongs z x && belongs z y &&
    (get (get (get t z.snd.snd) x.snd.snd) y.snd.snd).ok)

def makeGates (s v ts : W) :=
  W.pair (mapW ts (unary 0 s v))
    (.pair (mapW ts (fun z => mapW ts (fun x => mapW ts (ternary s v z x))))
      (.pair (mapW ts (fun z => mapW ts (binary true s v z)))
        (.pair (mapW ts (fun z => mapW ts (binary false s v z)))
          (.pair (mapW ts (unary 1 s v)) (mapW ts (unary 2 s v))))))

variable {s v z x y : W → W}
theorem active_poly (hz : m.poly z) : m.poly (fun w => W.bit (active (z w))) :=
  m.both (m.neg (m.eq hz (m.const .nil))) (m.eq (m.left (m.right hz)) (m.const .nil))

theorem belongs_poly (hz : m.poly z) (hx : m.poly x) :
    m.poly (fun w => W.bit (belongs (z w) (x w))) :=
  m.both (active_poly hx) (m.eq (m.left hz) (m.left hx))

theorem gateAt_poly (hs : m.poly s) (hv : m.poly v) (hz : m.poly z) :
    m.poly (fun w => gateAt (s w) (v w) (z w)) :=
  get_poly (m.right (m.right (m.right (m.right hs)))) (get_poly hv (m.left hz))

theorem unary_poly (k : ℕ) (hs : m.poly s) (hv : m.poly v) (hz : m.poly z) :
    m.poly (fun w => unary k (s w) (v w) (z w)) := by
  have c := m.right (m.right (m.right (gateAt_poly hs hv hz)))
  have j := m.right (m.right hz)
  match k with
  | 0 => exact m.both (active_poly hz) (m.const (.bit true))
  | 1 => exact m.both (active_poly hz) (m.either (get_poly (m.left c) j) (m.eq j (m.left (m.right hs))))
  | _+2 => exact m.both (active_poly hz) (get_poly (m.right c) j)

theorem binary_poly (k : Bool) (hs : m.poly s) (hv : m.poly v) (hz : m.poly z) (hx : m.poly x) :
    m.poly (fun w => binary k (s w) (v w) (z w) (x w)) := by
  have c := m.right (gateAt_poly hs hv hz)
  have b : m.poly (fun w => if k then (gateAt (s w) (v w) (z w)).snd.fst
      else (gateAt (s w) (v w) (z w)).snd.snd.fst) := by
    cases k
    · exact m.left (m.right c)
    · exact m.left c
  exact m.both (m.both (active_poly hz) (belongs_poly hz hx))
    (get_poly (get_poly b (m.right (m.right hz))) (m.right (m.right hx)))

theorem ternary_poly (hs : m.poly s) (hv : m.poly v) (hz : m.poly z)
    (hx : m.poly x) (hy : m.poly y) :
    m.poly (fun w => ternary (s w) (v w) (z w) (x w) (y w)) :=
  m.both (m.both (m.both (active_poly hz) (belongs_poly hz hx)) (belongs_poly hz hy))
    (get_poly (get_poly (get_poly (m.left (gateAt_poly hs hv hz))
      (m.right (m.right hz))) (m.right (m.right hx))) (m.right (m.right hy)))

theorem make_poly {ts : W → W} (hs : m.poly s) (hv : m.poly v) (ht : m.poly ts) :
    m.poly (fun w => makeGates (s w) (v w) (ts w)) := by
  have u (k : ℕ) := map_poly (v:=fun w => unary k (s w) (v w)) ht
    (unary_poly k (pre hs) (pre hv) (m.right m.identity))
  have b (k : Bool) := map_poly
    (v:=fun w z => mapW (ts w) (binary k (s w) (v w) z)) ht
    (map_poly (v:=fun w => binary k (s w.fst) (v w.fst) w.snd) (pre ht)
      (binary_poly k (pre (pre hs)) (pre (pre hv)) (pre (m.right m.identity))
        (m.right m.identity)))
  have t := map_poly (v:=fun w z => mapW (ts w)
    (fun x => mapW (ts w) (ternary (s w) (v w) z x))) ht
    (map_poly (v:=fun w x => mapW (ts w.fst) (ternary (s w.fst) (v w.fst) w.snd x)) (pre ht)
      (map_poly (v:=fun w => ternary (s w.fst.fst) (v w.fst.fst) w.fst.snd w.snd)
        (pre (pre ht)) (ternary_poly (pre (pre (pre hs))) (pre (pre (pre hv)))
          (pre (pre (m.right m.identity))) (pre (m.right m.identity)) (m.right m.identity))))
  exact m.pair (u 0) (m.pair t (m.pair (b true) (m.pair (b false) (m.pair (u 1) (u 2)))))

end SharpFlow.Advice.Eliminate.LiftPoly
