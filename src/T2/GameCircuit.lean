import T2.GameSemantics
import GamePolyOffset
import GamePolyTyped

namespace FinalT2.GameCircuit
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate UniformWork
open GamePoly Build Slots Polish
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000
variable {L : Class} {m : Native L}

def position (s e : W) := W.nat ((incident s).list.idxOf e)
def target (s e : W) := (get s.snd.snd.fst e).snd.fst
def offset (s e : W) := W.nat ((Move.fibre s.fst.fst (target s) e).list.idxOf e)
def readBit (s i : W) :=
  let e := get (incident s) (.nat 0)
  ret (.pair (position s e) (.pair (offset s.fst e) i))
def readOut (s e j : W) := ret (.pair (position s e) j)

variable {a b c : W → W}
theorem pos_poly (s : m.poly a) (e : m.poly b) :
    m.poly fun w => position (a w) (b w) :=
  m.pos e (m.compose s (incident_poly m))

theorem target_poly (s : m.poly a) (e : m.poly b) :
    m.poly fun w => target (a w) (b w) :=
  m.left (m.right (get_poly (m.left (m.right (m.right s))) e))

theorem offset_poly (s : m.poly a) (e : m.poly b) :
    m.poly fun w => offset (a w) (b w) :=
  m.pos e (Move.fibre_poly (m.left (m.left s)) (target_poly (pre s) (m.right m.identity)) e)

theorem bit_poly (s : m.poly a) (i : m.poly b) :
    m.poly fun w => readBit (a w) (b w) := by
  have e := get_poly (m.compose s (incident_poly m)) (m.const (.nat 0))
  exact ret_poly (m.pair (pos_poly s e) (m.pair (offset_poly (m.left s) e) i))

theorem out_poly (s : m.poly a) (e : m.poly b) (j : m.poly c) :
    m.poly fun w => readOut (a w) (b w) (c w) := ret_poly (m.pair (pos_poly s e) j)

def clause (s t : W) :=
  let a := t.snd
  let i := a.fst
  let j := a.snd.fst
  let k := a.snd.snd
  let w := readBit s
  if t.fst = .nat 0 then Polish.compare (w k) (conj (w i) (w j))
  else if t.fst = .nat 1 then Polish.compare (w a.snd) (neg (w i))
  else if t.fst = .nat 2 then Polish.compare (w a.snd) (w i)
  else if t.fst = .nat 3 then Polish.compare (w a) (ret (.bit true))
  else if t.fst = .nat 4 then Polish.compare (w a) (ret (.bit false))
  else Polish.compare (w k) (readOut s i j)

def active (s r : W) := if r.fst.ok then clause s r.snd else ret (.bit true)
def gates (s : W) :=
  many true (.bit true) (seq ((flagged s).list.map (active s)))

theorem clause_poly (s : m.poly a) (t : m.poly b) :
    m.poly (fun z => clause (a z) (b z)) := by
  have v := m.right t
  have i := m.left v
  have j := m.left (m.right v)
  have k := m.right (m.right v)
  have q := m.left t
  have x := bit_poly s i
  have y := bit_poly s j
  have z := bit_poly s k
  have r := bit_poly s (m.right v)
  have p := bit_poly s v
  exact Slots.ifEq m 0 q (compare_poly z (conj_poly x y))
    (Slots.ifEq m 1 q (compare_poly r (neg_poly x))
      (Slots.ifEq m 2 q (compare_poly r x)
        (Slots.ifEq m 3 q (compare_poly p (m.const (ret (.bit true))))
          (Slots.ifEq m 4 q (compare_poly p (m.const (ret (.bit false))))
            (compare_poly z (out_poly s i j))))))

theorem gates_poly (m : Native L) : m.poly gates := by
  have s := m.left m.identity
  have t := m.right m.identity
  have act : m.poly (fun u => active u.fst u.snd) :=
    m.branch (m.left t) (clause_poly s (m.right t)) (m.const (ret (.bit true)))
  have e := many_poly true (.bit true) (m.map (flagged_poly m) act)
  have xx (u v : W) : (W.pair u v).fst = u := rfl
  have yy (u v : W) : (W.pair u v).snd = v := rfl
  simp only [xx,yy] at e
  exact e

def batch (u : W) := seq (u.fst.snd.fst.list.map (fun i => gates (.pair u i)))

theorem batch_poly (m : Native L) : m.poly batch :=
  m.map (m.left (m.right (m.left m.identity))) (gates_poly m)

variable {M : Bundle} {T j : ℕ} (s : Source M T j) (x : M.X)
    (degrees : M.game.LocalSizes T j)
def name : GameTuple.Terminal s x → W
  | .inl b => .bit b
  | .inr (e,.inl j) => .pair (.nat (GameTuple.ix s x e).val) (Slots.pin s j)
  | .inr (e,.inr (k,i)) => .pair (.nat (GameTuple.ix s x e).val) (.pair (.nat k.val) (Slots.wire s i))

theorem name_injective : Function.Injective (name s x) := by
  letI := s.eqI
  letI := s.eqJ
  have eq (e f : Tight.Old M x) :
      (GameTuple.ix s x e).val = (GameTuple.ix s x f).val ↔ e = f :=
    ⟨fun h => GameTuple.ix_unique s x (Fin.ext h),fun h => h ▸ rfl⟩
  rintro (b|⟨e,j|⟨k,i⟩⟩) (c|⟨f,t|⟨l,h⟩⟩) <;>
    simp [name,eq,Slots.wire,Slots.pin,addr,idx_inj,Fin.ext_iff]

theorem target_ok (e : M.E) :
    letI := s.eqY
    target (state s) (edgeId s e) = addr s.state.order.Y (M.game.right e) := by
  letI := s.eqE
  letI := s.eqY
  change (GamePoly.read (state s).snd.snd.fst (s.state.order.E.rank e).val).snd.fst = _
  rw [read_edge]
  rfl

theorem position_ok (e : Tight.Old M x) :
    position (localState s x) (edgeId s e.val) = .nat (GameTuple.ix s x e).val := by
  letI := s.eqE
  letI := s.eqX
  have inj : Function.Injective (edgeId s) := fun _ _ h => (addr_eq _ _ _).mp h
  rw [position,incident_ok]
  exact congrArg W.nat (Book.locate (Data.incident s.state x)
    (f:=fun y => edgeId s y.val) (inj.comp Subtype.val_injective) e)

theorem offset_ok (e : M.E) :
    offset (state s) (edgeId s e) = .nat (GameTuple.slotAt s degrees _ (M.game.home e)).val := by
  letI := s.eqY
  letI := s.eqE
  have eq (x y : M.E) : target (state s) (edgeId s x) = target (state s) (edgeId s y) ↔
      M.game.right x = M.game.right y := by rw [target_ok,target_ok,addr_eq]
  have inj : Function.Injective (edgeId s) := fun _ _ h => (addr_eq _ _ _).mp h
  change W.nat ((Move.fibre (ids s.state.order.E.items.length) (target (state s))
    (edgeId s e)).list.idxOf (edgeId s e)) = _
  rw [ids_addr]
  change W.nat ((Move.fibre (tab s.state.order.E (edgeId s)) (target (state s))
    (edgeId s e)).list.idxOf (edgeId s e)) = _
  rw [Move.fibre_ok s.state.order.E M.game.right (edgeId s) _ eq e]
  exact congrArg W.nat (Book.locate (s.state.order.E.fibre M.game.right (M.game.right e))
    (f:=fun y => edgeId s y.val) (inj.comp Subtype.val_injective) ⟨e,rfl⟩)

variable {d : W → GameTuple.Terminal s x} (good : ∀ i, d (name s x i) = i)
include good

theorem const_ok (b : Bool) : Encodes d (ret (.bit b)) (.ret (.inl b)) :=
  ret_ok (good (.inl b))

theorem bit_ok (i : s.state.P.I) :
    Encodes d (readBit (localState s x) (Slots.wire s i)) (GameTuple.pin s degrees x i) := by
  unfold readBit
  rw [Emit.anchor_ok]
  change Encodes d (ret (.pair (position (localState s x) (edgeId s (GameTuple.chosen s x).val))
    (.pair (offset (state s) (edgeId s (GameTuple.chosen s x).val)) (Slots.wire s i)))) _
  rw [position_ok,offset_ok s degrees]
  exact ret_ok (good (.inr (GameTuple.chosen s x,
    .inr (GameTuple.slotAt s degrees _ (M.game.home (GameTuple.chosen s x).val),i))))

theorem out_ok (e : Tight.Old M x) (j : s.state.P.J) :
    Encodes d (readOut (localState s x) (edgeId s e.val) (Slots.pin s j))
      (.ret (.inr (e,.inl j))) := by
  rw [readOut,position_ok]
  exact ret_ok (good (.inr (e,.inl j)))
theorem clause_ok (p : GameTuple.Row s x) :
    Encodes d (clause (localState s x) (address s x p)) (GameTuple.clause s degrees x p) := by
  have w := bit_ok s x degrees good
  rcases p with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩)
  · exact compare_ok (w k) (conj_ok (w i) (w j))
  · exact compare_ok (w j) (neg_ok (w i))
  · exact compare_ok (w j) (w i)
  · exact compare_ok (w i) (const_ok s x good true)
  · exact compare_ok (w i) (const_ok s x good false)
  · exact compare_ok (w i) (out_ok s x good e j)

theorem active_ok (p : GameTuple.Row s x) :
    Encodes d (active (localState s x) (.pair (.bit ((Book.input s).flags x p)) (address s x p)))
      (GameTuple.active s degrees x p) := by
  have e : GameTuple.flag s x p = (Book.input s).flags x p := rfl
  simp only [active,W.fst,W.snd,W.ok,GameTuple.active,e]
  split
  · exact clause_ok s x degrees good p
  · exact const_ok s x good true

theorem gates_ok :
    Encodes d (gates (localState s x)) (GameTuple.circuit s degrees x) := by
  letI := s.eqX
  rw [gates,flagged_ok s x (Book.input s),tab_list,List.map_map]
  exact many_ok true (good (.inl true)) (Data.slots s.state x).items _
      (GameTuple.active s degrees x) (active_ok s x degrees good)

omit good
private theorem tabulate {A : Type} [DecidableEq A] (I : Work.Index A) (f : W → W) :
    seq ((ids I.items.length).list.map f) = tab I (fun y => f (addr I y)) := by
  rw [ids_addr,tab_list,List.map_map]
  rfl

theorem batch_ok : batch (state s) = tab s.state.order.X (fun y => gates (localState s y)) := by
  letI := s.eqX
  unfold batch localState
  exact tabulate s.state.order.X (fun i => gates (.pair (state s) i))

theorem writes :
    letI := s.eqX
    let parser := Function.invFun (name s x)
    (GamePoly.read (batch (state s)) (idx s.state.order.X x)).list.foldr
      (Polish.run parser) [] = [GameTuple.circuit s degrees x] := by
  letI := s.eqX
  dsimp only
  rw [batch_ok,GamePoly.idx,read_tab]
  exact gates_ok s x degrees (Function.leftInverse_invFun (name_injective s x)) []

#print axioms batch_poly
#print axioms writes
end FinalT2.GameCircuit
