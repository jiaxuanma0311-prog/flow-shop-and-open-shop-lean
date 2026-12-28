import LiftPolyBase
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


def fibre (ids : W) (f : W → W) (e : W) :=
  seq (ids.list.filter fun a => decide (f a = f e))
def number (ids : W) (f : W → W) (e : W) := seek e (fibre ids f e)

theorem number_poly {a b : W → W} {f : W → W → W} (ha : m.poly a) (hb : m.poly b)
    (hf : m.poly (fun s => f s.fst s.snd)) :
    m.poly (fun s => number (a s) (f s) (b s)) := by
  have v := m.compose (m.pair m.identity hb) hf
  exact m.pos hb (m.keep ha (m.eq hf (pre v)))

theorem fibre_ok [DecidableEq A] [DecidableEq B] (a : Work.Index A) (t : A → B)
    (f : W → W) (b : Work.Index B) (hf : ∀ u, f (addr a u) = addr b (t u)) (e : A) :
    fibre (ids a.items.length) f (addr a e) =
      tab (a.fibre t (t e)) (fun x => addr a x.val) := by
  have equal : (fun y => decide (f (addr a y) = f (addr a e))) =
      (fun y => decide (t y = t e)) := by
    funext y
    simp only [hf,addr_eq]
  rw [fibre,ids_addr,tab_list,List.filter_map]
  simp only [Function.comp_def,equal]
  have h : ∀ u ∈ a.items.filter (fun y => decide (t y = t e)), t u = t e :=
    fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
  exact congrArg seq (List.attachWith_map_val (f:=addr a) h).symm

theorem number_ok [DecidableEq A] [DecidableEq B] (a : Work.Index A) (t : A → B)
    (f : W → W) (b : Work.Index B) (hf : ∀ u, f (addr a u) = addr b (t u))
    (bound : ∀ x, (a.fibre t x).items.length ≤ d) (e : A) :
    number (ids a.items.length) f (addr a e) = W.nat (MatrixWork.number a t bound e).val := by
  rw [number,fibre_ok a t f b hf]
  have inj : Function.Injective (fun x : {x // t x = t e} => addr a x.val) :=
    fun _ _ h => Subtype.ext ((addr_eq _ _ _).mp h)
  exact seek_ok _ _ inj ⟨e,rfl⟩

def side (s : W) (right : Bool) (i : W) : W :=
  let e := get s.snd.snd.fst i
  if right then e.snd.fst else e.fst

def position (s : W) (right : Bool) (i : W) :=
  number s.fst.fst (side s right) i

theorem side_poly {s i : W → W} (right : Bool) (hs : m.poly s) (hi : m.poly i) :
    m.poly (fun w => side (s w) right (i w)) := by
  have a := get_poly (m.left (m.right (m.right hs))) hi
  cases right
  · exact m.left a
  · exact m.left (m.right a)

theorem position_poly {s i : W → W} (right : Bool) (hs : m.poly s) (hi : m.poly i) :
    m.poly (fun w => position (s w) right (i w)) :=
  number_poly (f:=fun w => side (s w) right) (m.left (m.left hs)) hi
    (side_poly right (pre hs) (m.right m.identity))

variable {M : Bundle} {T a : ℕ} (s : Build.Source M T a)

theorem sideLeft (e : M.E) :
    letI := s.eqE
    letI := s.eqX
    side (state s) false (addr s.state.order.E e) =
      addr s.state.order.X (M.game.left e) := by
  letI := s.eqE
  letI := s.eqX
  unfold side
  change (GamePoly.read (state s).snd.snd.fst (s.state.order.E.rank e).val).fst = _
  rw [read_edge]
  rfl

theorem sideRight (e : M.E) :
    letI := s.eqE
    letI := s.eqY
    side (state s) true (addr s.state.order.E e) =
      addr s.state.order.Y (M.game.right e) := by
  letI := s.eqE
  letI := s.eqY
  unfold side
  change (GamePoly.read (state s).snd.snd.fst (s.state.order.E.rank e).val).snd.fst = _
  rw [read_edge]
  rfl

theorem ports_ok :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    ∀ (hl : ∀ x, (s.state.order.E.fibre M.game.left x).items.length ≤ d)
      (hr : ∀ y, (s.state.order.E.fibre M.game.right y).items.length ≤ d) (e : M.E),
    position (state s) false (addr s.state.order.E e) =
       .nat ((MatrixWork.ports (G:=M.game) s.state.order.E hl hr).l e).val ∧
    position (state s) true (addr s.state.order.E e) =
       .nat ((MatrixWork.ports (G:=M.game) s.state.order.E hl hr).r e).val := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  intro hl hr e
  exact ⟨number_ok _ _ _ _ (sideLeft s) hl e,number_ok _ _ _ _ (sideRight s) hr e⟩

end SharpFlow.Advice.Eliminate.LiftPoly
