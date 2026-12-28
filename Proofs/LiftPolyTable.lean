import LiftPolyValues
import LiftPolyPins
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


variable {M : Bundle} {T b : ℕ} (s : Build.Source M T b)

theorem make_ok (v : Fin n → M.X) (d : ℕ) :
    letI := s.eqX
    letI := s.eqI
    makeGates (state s) (vec s.state.order.X v)
      (tapeRows n (ids d) (ids s.state.I.items.length)) =
    Gate.table (MatrixWork.tape n d s.state.I) (fn s v d) := by
  letI := s.eqX
  letI := s.eqI
  rw [makeGates,tape_ok]
  simp only [Gate.table,Gate.tab,tab,mapW,codeList,list_seq,List.map_map,Function.comp_def,
    bits_ok,one_ok,zero_ok,band_ok,bnot_ok,copy_ok]

def tapeAt (n : ℕ) (s size : W) := tapeRows n size s.fst.snd.snd.snd.snd.fst
def pinsAt (n : ℕ) (s size : W) :=
  pinRows n size s.fst.snd.snd.snd.snd.fst s.fst.snd.snd.snd.snd.snd

def bundle (e y x o gates pins : W) :=
  W.pair e (.pair y (.pair x (.pair o (.pair gates pins))))

def row (n : ℕ) (s size e : W) :=
  let ts := tapeAt n s size
  let js := pinsAt n s size
  let v := endpoint s false e
  bundle e (endpoint s true e) v (seek .nil ts) (makeGates s v ts) (indices s e ts js)

def listing (n : ℕ) (s size : W) := mapW (phrases n s.fst.fst) (row n s size)

def out (n : ℕ) (s size : W) :=
  W.pair (ord (tapeAt n s size)) (.pair (ord (pinsAt n s size)) (listing n s size))

section
variable {u sz e : W → W}
theorem tapeAt_poly (n : ℕ) (hu : m.poly u) (hz : m.poly sz) :
    m.poly (fun w => tapeAt n (u w) (sz w)) :=
  tapeRows_poly n hz (m.left (m.right (m.right (m.right (m.right (m.left hu))))))

theorem pinsAt_poly (n : ℕ) (hu : m.poly u) (hz : m.poly sz) :
    m.poly (fun w => pinsAt n (u w) (sz w)) :=
  let i := m.right (m.right (m.right (m.right (m.left hu))))
  pinRows_poly n hz (m.left i) (m.right i)

theorem row_poly (n : ℕ) (hu : m.poly u) (hz : m.poly sz) (he : m.poly e) :
    m.poly (fun w => row n (u w) (sz w) (e w)) :=
  let t := tapeAt_poly n hu hz
  let p := pinsAt_poly n hu hz
  let x := endpoint_poly false hu he
  m.pair he (m.pair (endpoint_poly true hu he) (m.pair x (m.pair (m.pos (m.const .nil) t)
    (m.pair (make_poly hu x t) (indices_poly hu he t p)))))

theorem listing_poly (n : ℕ) (hu : m.poly u) (hz : m.poly sz) :
    m.poly (fun w => listing n (u w) (sz w)) :=
  map_poly (v:=fun w => row n (u w) (sz w)) (phrases_poly n (m.left (m.left hu)))
    (row_poly n (pre hu) (pre hz) (m.right m.identity))

theorem out_poly (n : ℕ) (hu : m.poly u) (hz : m.poly sz) :
    m.poly (fun w => out n (u w) (sz w)) :=
  m.pair (ord_poly (tapeAt_poly n hu hz)) (m.pair (ord_poly (pinsAt_poly n hu hz))
    (listing_poly n hu hz))
end

noncomputable def expected (p : M.game.Ports d) (e : Fin n → M.E) : W :=
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  let t := MatrixWork.tape n d s.state.I
  let j := MatrixWork.pins n d s.state.I s.state.J
  let l := (M.game.parallel n).left e
  bundle (vec s.state.order.E e) (vec s.state.order.Y ((M.game.parallel n).right e))
    (vec s.state.order.X l) (Gate.ident t none) (Gate.table t (fn s l d))
    (Gate.tab j (fun i => Gate.ident t (lifted s p e i)))

theorem output_ok :
    letI := s.eqI
    seek .nil (tapeRows n (ids d) (ids s.state.I.items.length)) =
      Gate.ident (MatrixWork.tape n d s.state.I) none := by
  letI := s.eqI
  rw [tape_ok]
  exact seek_ok _ _ (tape_inj _) none

theorem row_ok {p : M.game.Ports d} (hp : Assigned s p) (e : Fin n → M.E) :
    letI := s.eqE
    row n (state s) (ids d) (vec s.state.order.E e) = expected s p e := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  letI := s.eqJ
  have xt : tapeAt n (state s) (ids d) = tapeRows n (ids d) (ids s.state.I.items.length) := rfl
  have xp : pinsAt n (state s) (ids d) =
      pinRows n (ids d) (ids s.state.I.items.length) (ids s.state.J.items.length) := rfl
  simp only [row,xt,xp,left_ok,right_ok,make_ok,indices_ok s hp,output_ok s]
  rfl

theorem listed {p : M.game.Ports d} (hp : Assigned s p) (n : ℕ) :
    listing n (state s) (ids d) =
      tab (MatrixWork.words s.state.order.E n) (expected s p) := by
  letI := s.eqE
  change mapW (phrases n (ids s.state.order.E.items.length)) _ = _
  rw [phrases_ok]
  exact mapped _ _ _ _ (row_ok s hp)

theorem out_ok {p : M.game.Ports d} (hp : Assigned s p) (n : ℕ) :
    out n (state s) (ids d) =
      W.pair (ids (MatrixWork.tape n d s.state.I).items.length)
        (.pair (ids (MatrixWork.pins n d s.state.I s.state.J).items.length)
          (tab (MatrixWork.words s.state.order.E n) (expected s p))) := by
  letI := s.eqI
  letI := s.eqJ
  have xt : tapeAt n (state s) (ids d) = tapeRows n (ids d) (ids s.state.I.items.length) := rfl
  have xp : pinsAt n (state s) (ids d) =
      pinRows n (ids d) (ids s.state.I.items.length) (ids s.state.J.items.length) := rfl
  simp only [out,listed s hp,xt,xp,tape_ok,pins_ok,ord,tab_list,List.length_map]
  rfl

end SharpFlow.Advice.Eliminate.LiftPoly
