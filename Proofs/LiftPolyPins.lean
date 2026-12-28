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


def coord (s e j : W) := get (get s.snd.snd.fst e).snd.snd j

def route (s e q : W) := if q = position s true e then W.nil
  else W.pair (position s false e) q

def resolve (s v i : W) : W :=
  let a := i.fst
  let e := get v a
  let x := i.snd.snd
  if i = .nil then .nil
  else if i.snd.fst = .nat 0 then .pair a (.pair .nil (coord s e x))
    else .pair a (.pair (route s e x.fst) x.snd)

def indices (s v ts js : W) := mapW js (fun j => seek (resolve s v j) ts)

variable {s e q j : W → W}

theorem coord_poly (hs : m.poly s) (he : m.poly e) (hj : m.poly j) :
    m.poly (fun w => coord (s w) (e w) (j w)) :=
  get_poly (m.right (m.right (get_poly (m.left (m.right (m.right hs))) he))) hj

theorem route_poly (hs : m.poly s) (he : m.poly e) (hq : m.poly q) :
    m.poly (fun w => route (s w) (e w) (q w)) := by
  have k := m.branch (m.eq hq (position_poly true hs he)) (m.const .nil)
    (m.pair (position_poly false hs he) hq)
  simp only [W.ok,decide_eq_true_eq] at k
  exact k

theorem resolve_poly (hs : m.poly s) (he : m.poly e) (hj : m.poly j) :
    m.poly (fun w => resolve (s w) (e w) (j w)) := by
  have u := m.left hj
  have x := m.right (m.right hj)
  have p := get_poly he u
  have k := m.branch (m.eq hj (m.const .nil)) (m.const .nil)
    (ifEq m 0 (m.left (m.right hj)) (m.pair u (m.pair (m.const .nil) (coord_poly hs p x)))
      (m.pair u (m.pair (route_poly hs p (m.left x)) (m.right x))))
  simp only [W.ok,decide_eq_true_eq] at k
  exact k

theorem indices_poly (hs : m.poly s) (he : m.poly e) (ht : m.poly q) (hj : m.poly j) :
    m.poly (fun w => indices (s w) (e w) (q w) (j w)) :=
  map_poly (v:=fun w j => seek (resolve (s w) (e w) j) (q w)) hj
    (m.pos (resolve_poly (pre hs) (pre he) (m.right m.identity)) (pre ht))

section
variable {M : Bundle} {T a : ℕ} (u : Build.Source M T a)

def Assigned (p : M.game.Ports d) :=
  letI := u.eqE
  ∀ e, position (state u) false (addr u.state.order.E e) = W.nat (p.l e).val ∧
    position (state u) true (addr u.state.order.E e) = W.nat (p.r e).val

theorem coord_ok (v : M.E) (b : u.state.P.J) :
    letI := u.eqE
    letI := u.eqI
    letI := u.eqJ
    coord (state u) (addr u.state.order.E v) (addr u.state.J b) =
      addr u.state.I (u.state.P.net.wires v b) := by
  letI := u.eqE
  letI := u.eqI
  letI := u.eqJ
  change get (GamePoly.read (state u).snd.snd.fst
    (u.state.order.E.rank v).val).snd.snd (addr u.state.J b) = _
  rw [read_edge]
  exact get_tab u.state.J (fun j => addr u.state.I (u.state.P.net.wires v j)) b

def lifted (p : M.game.Ports d) (v : Fin n → M.E) :
    Readout n d u.state.P.I u.state.P.J → Tape n d u.state.P.I
  | none => none
  | some (a,.inl j) => some (a,none,u.state.P.net.wires (v a) j)
  | some (a,.inr (q,i)) => if q = p.r (v a) then some (a,none,i)
    else some (a,some (p.l (v a),q),i)

variable {p : M.game.Ports d} (hp : Assigned u p) (v : Fin n → M.E)
include hp

theorem resolve_ok (b : Readout n d u.state.P.I u.state.P.J) :
    letI := u.eqE
    letI := u.eqI
    letI := u.eqJ
    resolve (state u) (vec u.state.order.E v) (addressP u.state.I u.state.J b) =
      addressT u.state.I (lifted u p v b) := by
  letI := u.eqE
  letI := u.eqI
  letI := u.eqJ
  rcases b with (_|⟨x,j|⟨q,i⟩⟩)
  · simp [resolve,addressP,lifted,addressT]
  · simp [resolve,addressP,lifted,addressT,port,vec_at,coord_ok,W.fst,W.snd]
  · by_cases h : q = p.r (v x) <;>
      simp [resolve,addressP,lifted,addressT,port,vec_at,W.fst,W.snd,route,
        (hp (v x)).1,(hp (v x)).2,Fin.ext_iff.symm,h]

theorem indices_ok :
    letI := u.eqE
    letI := u.eqI
    letI := u.eqJ
    indices (state u) (vec u.state.order.E v)
      (tapeRows n (ids d) (ids u.state.I.items.length))
      (pinRows n (ids d) (ids u.state.I.items.length) (ids u.state.J.items.length)) =
    Gate.tab (MatrixWork.pins n d u.state.I u.state.J)
      (fun j => Gate.ident (MatrixWork.tape n d u.state.I) (lifted u p v j)) := by
  letI := u.eqE
  letI := u.eqI
  letI := u.eqJ
  rw [indices,tape_ok,pins_ok]
  refine mapped _ _ (fun j => addr (MatrixWork.tape n d u.state.I) (lifted u p v j)) _ ?_
  intro j
  rw [resolve_ok u hp v,seek_ok _ _ (tape_inj _)]

end
end SharpFlow.Advice.Eliminate.LiftPoly
