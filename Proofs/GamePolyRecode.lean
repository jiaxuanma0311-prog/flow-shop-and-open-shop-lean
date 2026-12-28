import GamePolyRecodeProof
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace RecodeStep
variable {L : Class} {m : Native L}

set_option exponentiation.threshold 4200
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 3500000

def localData (ctx : W) := W.pair ctx.fst.fst (oldLeft ctx.fst ctx.snd.fst)
def payload (ctx : W) := Incidence.row ctx.fst ctx.snd.fst ctx.snd.snd

/-- Only the supplied raw row and the previous state are read. The
    answer wires are ordered by the extra Boolean slot first and then
    the pins of the incoming alphabet. -/
def prepare (a data : W) :=
  let wr := a.snd.snd.snd.fst
  let raw := a.snd.snd.snd.snd
  config raw.fst.list.length wr (Book.book data)
    (ids ((Slots.pins data).list.length+1)) (table raw)

def run (ctx : W) := augment (prepare (payload ctx) (localData ctx))

theorem prep_poly (ops : CheckOps m) : m.poly (fun x => prepare (payload x) (localData x)) := by
  have c := m.left m.identity
  have e := m.left (m.right m.identity)
  have step := m.right (m.right m.identity)
  have y : m.poly localData := m.pair (m.left c) (oldLeft_poly c e)
  have item : m.poly payload := row_poly c e step
  have raw := m.right (m.right (m.right (m.right item)))
  have outs := m.left (m.right (m.right (m.right item)))
  have k : m.poly (fun x => ids ((Slots.pins (localData x)).list.length+1)) := by
    simpa only [ids,Nat.one_mul] using m.tabs (m.compose y (pins_poly m)) 1 1
  exact (m.pair (m.len (m.left raw)) (m.pair outs
    (m.pair (m.compose y (Book.book_poly ops)) (m.pair k (m.compose raw (table_poly m))))))

theorem run_poly (ops : CheckOps m) : m.poly run := by
  have h := m.compose (prep_poly ops) (augment_poly m)
  exact h

variable {M : Bundle} {u a A C k : ℕ} (s : Source M (u^8) a)
    {D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)}
    (v : Physical D) (Z : D.D.Z ↪ W) (ht : 16 ≤ u^8) (ha : 225 ≤ a)

theorem alphabet_ok (x : M.X) :
    Book.book (localState s x) =
      tab ((s.prepare v).letters.prod Work.Index.bool)
        (letter s.state.J.opt s.state.P.augmented (s.prepare v).bits) := by
  rw [Book.book_ok]
  change seq ((Book.alphabet s).items.map (Book.record s)) =
    seq ((Book.alphabet s).items.map (letter s.state.J.opt s.state.P.augmented (Book.input s).bits))
  apply congrArg seq
  apply List.map_congr_left
  intro z _
  unfold Book.record letter
  apply congrArg (W.pair (Book.wordBits s z))
  simp only [label,tab,Work.Index.opt,List.map_cons,List.map_map,seq,Function.comp_def]
  rfl

theorem pins_length (x : M.X) : (Slots.pins (localState s x)).list.length + 1 =
    s.state.J.opt.items.length := by
  rw [pins_ok]
  simp only [tab_list,List.length_map,Work.Index.opt,List.length_cons]

theorem run_ok (e : M.E) (i : s.state.P.I) (ρ : D.D.R) :
    letI := s.eqX
    letI := s.eqJ
    letI := s.eqS
    letI := D.eqR
    let b := s.prepare v
    let x := M.game.left e
    let B := Build.retarget b.coding (Build.adapt v.key.canonical
      ((b.run D ht ha x).1.2 (⟨e,rfl⟩,i) ρ))
    let V := Build.convert (b.letters.prod Work.Index.bool) s.state.J.opt s.state.P.augmented B
    Sparse.Lists V.net (fun n => W.nat n.val)
      (run (.pair (Incidence.data s v Z ht ha)
        (.pair (edgeId s e) (.pair (Slots.wire s i) (addr D.seed ρ))))) := by
  letI := s.eqX
  letI := s.eqJ
  letI := s.eqS
  letI := D.eqR
  let b := s.prepare v
  let x := M.game.left e
  let j : s.state.P.Position x := (⟨e,rfl⟩,i)
  let B := Build.retarget b.coding (Build.adapt v.key.canonical
    ((b.run D ht ha x).1.2 j ρ))
  let h : Build.Mask B.net := provide b v ht ha x j ρ
  let info := Incidence.data s v Z ht ha
  let ctx := W.pair info (.pair (edgeId s e) (.pair (Slots.wire s i) (addr D.seed ρ)))
  have w : localData ctx = localState s x := by
    change W.pair (state s) (oldLeft (Incidence.data s v Z ht ha) (edgeId s e)) = _
    rw [oldLeft_ok]
    rfl
  have outs : (payload ctx).snd.snd.snd.fst =
      tab (Work.Index.fin _) (fun t => W.nat (B.write t).val) := by
    unfold payload ctx info
    simp only [pref,suff,Incidence.row_ok]
    rfl
  have raw : (payload ctx).snd.snd.snd.snd = gateTable (Work.Index.fin D.l) h := by
    unfold payload ctx info
    simp only [pref,suff,Incidence.row_ok]
    rfl
  have size : (gateTable (Work.Index.fin D.l) h).fst.list.length = D.l := by
    simp [gateTable,Work.Index.size,W.fst]
  have p : prepare (payload ctx) (localData ctx) =
      src (b.letters.prod Work.Index.bool) s.state.J.opt s.state.P.augmented B
        (table (gateTable (Work.Index.fin D.l) h)) := by
    simp only [prepare,raw,outs,w,pins_length,alphabet_ok s v,size]
    rfl
  change Sparse.Lists (Build.convert (b.letters.prod Work.Index.bool) s.state.J.opt
      s.state.P.augmented B).net (fun n => W.nat n.val) (augment (prepare (payload ctx) (localData ctx)))
  rw [p]
  exact convert_ok _ _ _ B _ (table_ok h)

#print axioms run_poly
#print axioms run_ok

end RecodeStep
end SharpFlow.Advice.Eliminate.GamePoly

