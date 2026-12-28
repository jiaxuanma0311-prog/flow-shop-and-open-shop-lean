import GamePolyMove
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots
namespace Incidence
variable {L : Class} (m : Native L)

def dimensions (c : W) := (Slots.get c.snd (.nat 0)).fst
def all (c : W) :=
  let d := dimensions c
  cross d.snd.fst (cross c.fst.fst.fst (cross (tape c) d.fst))
def oldLeft (c e : W) := (Slots.get c.fst.snd.snd.fst e).fst
def row (c e seed : W) :=
  let l := oldLeft c e
  let pos := points (.pair c.fst l)
  let i := W.nat (pos.list.idxOf (.pair e seed.fst))
  Slots.get (Slots.get (Slots.get c.snd l).snd i) seed.snd

def target (c y : W) :=
  let e := y.snd.fst
  W.pair (oldLeft c e) (Slots.get (row c e y.snd.snd).fst y.fst)

theorem dimensions_poly : m.poly dimensions :=
  m.left (get_poly (m.right m.identity) (m.const (.nat 0)))

theorem all_poly : m.poly all := by
  have d := dimensions_poly m
  exact cross_poly (m.left (m.right d)) (cross_poly (m.left (m.left (m.left m.identity)))
    (cross_poly (tape_poly m) (m.left d)))

variable {m} {x y z : W → W}
theorem oldLeft_poly (c : m.poly x) (e : m.poly y) : m.poly (fun s => oldLeft (x s) (y s)) :=
  m.left (get_poly (m.left (m.right (m.right (m.left c)))) e)

theorem row_poly (c : m.poly x) (e : m.poly y) (r : m.poly z) :
    m.poly (fun s => row (x s) (y s) (z s)) := by
  have l := oldLeft_poly c e
  have p := m.compose (m.pair (m.left c) l) (points_poly m)
  have i := m.pos (m.pair e (m.left r)) p
  exact get_poly (get_poly (m.right (get_poly (m.right c) l)) i) (m.right r)

theorem target_poly (c : m.poly x) (v : m.poly y) :
    m.poly (fun s => target (x s) (y s)) := by
  have e := m.left (m.right v)
  exact m.pair (oldLeft_poly c e)
    (get_poly (m.left (row_poly c e (m.right (m.right v)))) (m.left v))

def group (c v : W) := Move.fibre (all c) (target c) v

theorem group_poly (c : m.poly x) (v : m.poly y) :
    m.poly (fun s => group (x s) (y s)) := by
  have e := Move.fibre_poly (m.compose c (all_poly m)) (target_poly (pre c) (m.right m.identity)) v
  exact e

variable {M : Bundle} {u a A C k : ℕ} (s : Source M (u^8) a)
    {D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)}
    (v : Physical D) (Z : D.D.Z ↪ W) (ht : 16 ≤ u^8) (ha : 225 ≤ a)

def data := W.pair (state s) (tab s.state.order.X (Decode.supply s v Z ht ha))

def axis (s : Source M (u^8) a) (D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)) :=
  D.query.prod (s.state.order.E.prod (s.state.I.prod D.seed))

abbrev Item (s : Source M (u^8) a) (D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)) :=
  D.D.J × M.E × s.state.P.I × D.D.R

def addrRow (s : Source M (u^8) a) (D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M))
    (x : Item s D) :=
  letI := D.eqR
  letI := D.eqJ
  W.pair (addr D.query x.1)
    (.pair (edgeId s x.2.1) (.pair (Slots.wire s x.2.2.1) (addr D.seed x.2.2.2)))

theorem addr_inj : Function.Injective (addrRow s D) := by
  letI := D.eqR
  letI := D.eqJ
  letI := s.eqI
  letI := s.eqE
  rintro ⟨i,e,t,r⟩ ⟨j,f,z,a⟩
  simp [addrRow,addr_eq,edgeId,Slots.wire]

theorem dims_ok : dimensions (data s v Z ht ha) = Decode.header D := by
  change (Slots.get (tab s.state.order.X (Decode.supply s v Z ht ha)) (.nat 0)).fst = _
  letI : Nonempty M.X := Nonempty.map M.game.left inferInstance
  rw [Emit.first_at]
  rfl

theorem all_ok : all (data s v Z ht ha) = tab (axis s D) (addrRow s D) := by
  letI := D.eqR
  letI := D.eqJ
  letI := s.eqI
  letI := s.eqE
  rw [all,dims_ok]
  change cross (ids D.query.items.length)
    (cross (ids s.state.order.E.items.length)
      (cross (ids s.state.I.items.length) (ids D.seed.items.length))) = _
  rw [ids_addr,ids_addr,ids_addr,ids_addr,cross_tab,cross_tab,cross_tab]
  rfl

theorem oldLeft_ok (e : M.E) :
    letI := s.eqX
    oldLeft (data s v Z ht ha) (edgeId s e) = addr s.state.order.X (M.game.left e) := by
  letI := s.eqX
  exact congrArg W.fst (read_edge s e)

theorem loc_inj (x : M.X) : Function.Injective (location s x) := by
  letI := s.eqE
  letI := s.eqI
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp [location,Slots.wire,edgeId,addr_eq,Subtype.ext_iff]

theorem row_ok (e : M.E) (i : s.state.P.I) (ρ : D.D.R) :
    letI := D.eqR
    letI := s.eqX
    letI : Nonempty (s.state.P.Position (M.game.left e)) := ⟨(⟨e,rfl⟩),s.state.P.net.o⟩
    let b := (Book.input s).description ht ha (M.game.left e)
    let h := (Work.description.mp (show Nonempty (Work.Description (Bundle.Apply.length (u^8) a)
      (Build.Data.input s.state (M.game.left e)) (Book.input s).ordinal) from ⟨b⟩)).arity
    row (data s v Z ht ha) (edgeId s e) (.pair (Slots.wire s i) (addr D.seed ρ)) =
      Decode.rawRow Z v h b (⟨e,rfl⟩,i) ρ := by
  letI := D.eqR
  letI := s.eqX
  letI := s.eqE
  letI := s.eqI
  let p : s.state.P.Position (M.game.left e) := (⟨e,rfl⟩,i)
  let I := Build.Data.positions s.state (M.game.left e)
  rw [row,oldLeft_ok]
  dsimp only
  have ans : Slots.get (data s v Z ht ha).snd (addr s.state.order.X (M.game.left e)) = Decode.supply s v Z ht ha (M.game.left e) :=
    Slots.get_tab s.state.order.X (Decode.supply s v Z ht ha) _
  rw [ans]
  have h := Book.locate I (loc_inj s (M.game.left e)) p
  have t : (points (localState s (M.game.left e))).list.idxOf (location s (M.game.left e) p) =
      idx I p := by rw [points_ok]; exact h
  change Slots.get (Slots.get (Decode.supply s v Z ht ha (M.game.left e)).snd
      (.nat ((points (localState s (M.game.left e))).list.idxOf (location s (M.game.left e) p))))
    (addr D.seed ρ) = _
  rw [t]
  unfold Decode.supply Decode.answer
  dsimp only [W.snd]
  change Slots.get (Slots.get (tab I _) (addr I p)) (addr D.seed ρ) = _
  rw [Slots.get_tab,Slots.get_tab]

end Incidence

end SharpFlow.Advice.Eliminate.GamePoly
