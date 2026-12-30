import LiftPolyNumber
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


def phrases : ℕ → W → W
  | 0,_ => .pair .nil .nil
  | n+1,x => cross x (phrases n x)

theorem phrases_poly (n : ℕ) {x : W → W} (hx : m.poly x) :
    m.poly (fun s => phrases n (x s)) := by
  induction n with
  | zero => exact m.const _
  | succ n ih => exact cross_poly hx ih

theorem vec_cons [DecidableEq A] (i : Work.Index A) (x : A) (v : Fin n → A) :
    vec i (Fin.cons x v : Fin (n+1) → A) = W.pair (addr i x) (vec i v) := by
  simp only [vec,tab,Work.Index.fin,List.finRange_succ,List.map_cons,List.map_map,
    Function.comp_def,Fin.cons_zero,Fin.cons_succ,seq]

theorem phrases_ok [DecidableEq A] (i : Work.Index A) (n : ℕ) :
    phrases n (ids i.items.length) = tab (MatrixWork.words i n) (vec i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phrases,ih,ids_addr,cross_tab]
    simp only [MatrixWork.words,Work.Index.via,tab,List.map_map,Function.comp_def]
    apply congrArg seq
    apply List.map_congr_left
    rintro ⟨x,v⟩ _
    exact (vec_cons i x v).symm

def endpoint (s : W) (right : Bool) (e : W) := mapW e (side s right)

theorem endpoint_poly {s e : W → W} (right : Bool) (hs : m.poly s) (he : m.poly e) :
    m.poly (fun w => endpoint (s w) right (e w)) :=
  map_poly (v:=fun w => side (s w) right) he (side_poly right (pre hs) (m.right m.identity))

theorem mapped (i : Work.Index A) (f g : A → W) (u : W → W)
    (ok : ∀ x, u (f x) = g x) : mapW (tab i f) u = tab i g := by
  simp only [mapW,tab,codeList,list_seq,List.map_map,Function.comp_def,ok]

variable {M : Bundle} {T a : ℕ} (s : Build.Source M T a) (e : Fin n → M.E)

theorem left_ok :
    letI := s.eqE
    letI := s.eqX
    endpoint (state s) false (vec s.state.order.E e) =
      vec s.state.order.X ((M.game.parallel n).left e) := by
  letI := s.eqE
  letI := s.eqX
  exact mapped _ _ _ _ (fun i => sideLeft s (e i))

theorem right_ok :
    letI := s.eqE
    letI := s.eqY
    endpoint (state s) true (vec s.state.order.E e) =
      vec s.state.order.Y ((M.game.parallel n).right e) := by
  letI := s.eqE
  letI := s.eqY
  exact mapped _ _ _ _ (fun i => sideRight s (e i))

end SharpFlow.Advice.Eliminate.LiftPoly
