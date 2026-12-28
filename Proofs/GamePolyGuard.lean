import GamePolyGuardPack
import GamePolyRecode
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace GuardStep
variable {L : Class} {m : Native L}

set_option exponentiation.threshold 4200
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 3500000

def param (ctx : W) : W :=
  let read := (RecodeStep.payload ctx).snd.snd.fst
  let meta := RecodeStep.prepare (RecodeStep.payload ctx) (RecodeStep.localData ctx)
  let n := (dimensions ctx.fst).snd.snd.fst.list.length
  config (span meta) read (upper read n) (RecodeStep.run ctx)

def run (ctx : W) := augment (param ctx)

theorem param_poly (ops : CheckOps m) : m.poly param := by
  have data := m.left m.identity
  have d := m.compose data (dimensions_poly m)
  have s := m.len (m.left (m.right (m.right d)))
  have r := m.right m.identity
  have h : m.poly RecodeStep.payload := row_poly data (m.left r) (m.right r)
  have t := m.left (m.right (m.right h))
  have z := m.pair (span_poly (RecodeStep.prep_poly ops))
    (m.pair t (m.pair (upper_poly ops t s) (RecodeStep.run_poly ops)))
  exact z

theorem run_poly (ops : CheckOps m) : m.poly run := by
  have h := m.compose (param_poly ops) (augment_poly m)
  exact h

variable {M : Bundle} {u a A C k : ℕ} (s : Source M (u^8) a)
    {D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)}
    (v : Physical D) (Z : D.D.Z ↪ W) (ht : 16 ≤ u^8) (ha : 225 ≤ a)


theorem run_ok (e : M.E) (i : s.state.P.I) (ρ : D.D.R) :
    letI := s.eqX
    letI := s.eqJ
    letI := s.eqS
    letI := D.eqR
    let b := s.prepare v
    let x := M.game.left e
    Sparse.Lists (b.chip D ht ha v.key x (⟨e,rfl⟩,i) ρ).net (fun n => W.nat n.val)
      (run (.pair (Incidence.data s v Z ht ha)
        (.pair (edgeId s e) (.pair (Slots.wire s i) (addr D.seed ρ))))) := by
  letI := D.eqJ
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
  have w : RecodeStep.localData ctx = localState s x := by
    change W.pair (state s) (oldLeft (Incidence.data s v Z ht ha) (edgeId s e)) = _
    rw [oldLeft_ok]
    rfl
  have outs : (RecodeStep.payload ctx).snd.snd.snd.fst =
      tab (Work.Index.fin _) (fun t => W.nat (B.write t).val) := by
    unfold RecodeStep.payload ctx info
    simp only [pref,suff,Incidence.row_ok]
    rfl
  have raw : (RecodeStep.payload ctx).snd.snd.snd.snd = gateTable (Work.Index.fin D.l) h := by
    unfold RecodeStep.payload ctx info
    simp only [pref,suff,Incidence.row_ok]
    rfl
  have size : (gateTable (Work.Index.fin D.l) h).fst.list.length = D.l := by
    simp [gateTable,Work.Index.size,W.fst]
  have p : RecodeStep.prepare (RecodeStep.payload ctx) (RecodeStep.localData ctx) =
      RecodeStep.src (b.letters.prod Work.Index.bool) s.state.J.opt s.state.P.augmented B
        (RecodeStep.table (gateTable (Work.Index.fin D.l) h)) := by
    simp only [RecodeStep.prepare,raw,outs,w,RecodeStep.pins_length,RecodeStep.alphabet_ok s v,size]
    rfl
  let Y := b.letters.prod Work.Index.bool
  let V := (Work.Index.fin (Fintype.card D.D.S)).via D.number.symm
  let gate := Build.convert Y s.state.J.opt s.state.P.augmented B
  have reads : (RecodeStep.payload ctx).snd.snd.fst = ins D.query B := by
    unfold RecodeStep.payload ctx info
    simp only [pref,suff,Incidence.row_ok]
    rfl
  have dim : (dimensions ctx.fst).snd.snd.fst.list.length = Fintype.card D.D.S := by
    change (dimensions (Incidence.data s v Z ht ha)).snd.snd.fst.list.length = _
    rw [dims_ok]
    exact ids_length _
  have q : param ctx = src D.query gate (Build.limit V v.key.words) (RecodeStep.run ctx) := by
    dsimp only [param]
    rw [p,span_ok,dim,reads,upper_ok v.key V _ (width_ok B D.query)]
    unfold src gate
    rw [ins_ok]
  change Sparse.Lists (Build.protect D.query V gate v.key.good).net
    (fun n => W.nat n.val) (augment (param ctx))
  rw [q]
  exact protect_ok D.query gate _ V v.key.good (RecodeStep.run_ok s v Z ht ha e i ρ)

#print axioms run_poly
#print axioms run_ok


end GuardStep
end SharpFlow.Advice.Eliminate.GamePoly

