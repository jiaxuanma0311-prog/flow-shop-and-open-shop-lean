import GamePolyEndpoints
import GamePolyWidth
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Slots Build Incidence
namespace Next
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 10000
variable {M : Bundle} {u a : ℕ} (s : Source M (u^8) a)
    {p : Parameters} {E : Work.Provider p} (Q : Tables E)
    (ok : p.Fits a) (large : minimum p a ≤ u)
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (old : M.game.LocalSizes (u^8) a)
    (lbl : (decoder s (E:=E) ok large).D.Z ↪ W)
local notation "d₀" => decoder s (E:=E) ok large
local notation "v₀" => Q.scale ok large s.state.P
local notation "s₁" => Build.Update.source (s.step H Q ok large old)
local notation "w₀" => prepared s Q ok large lbl
local notation "P₀" => Trial.candidate (u^8)
local notation "d₁" => Bundle.Apply.degree (Bundle.Apply.length (u^8) a) p.A
local notation "L₀" => Chip.Layout (Batch.guardedLength s.state.P d₀) (d₀).D.J s.state.P.J d₁
local notation "q₀" => Next.round s Q ok large H

theorem cols_ok :
    (proofCols a p.A w₀).list.length = d₁ + 1 := by
  have e : (w₀).fst = ids u := rfl
  simp only [proofCols,column,expo,e,ids_length]
  rfl

theorem oldPins_ok : (oldPins w₀).list.length = Fintype.card s.state.P.J := by
  change (ids s.state.J.items.length).list.length = _
  rw [ids_length,Work.Index.size]

theorem inserted_ok : (inserted w₀).list.length = Fintype.card (d₀).D.J := by
  have t : dimensions (w₀).snd = Decode.header d₀ :=
    dims_ok s v₀ lbl _ _
  rw [inserted,t]
  change (ids (d₀).query.items.length).list.length = _
  rw [ids_length,Work.Index.size]

theorem private_ok : (privateW w₀).list.length = Batch.privateLength s.state.P d₀ := by
  have t : dimensions (w₀).snd = Decode.header d₀ :=
    dims_ok s v₀ lbl _ _
  have z : (w₀).snd.fst.fst.snd.snd.snd.fst = ids s.letters.items.length := rfl
  have i : (Decode.header d₀).snd.snd.snd = ids (d₀).l := rfl
  simp only [privateW,plus,times,column,inc,t,z,i,oldPins_ok,ids_length,
    Work.Index.size,Batch.privateLength,Raw.Recode.Tape,Fintype.card_option,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Batch.scaleWidth,Bundle.Apply.degree,pow_one]

theorem layout_ok : (layoutW a p.A w₀).list.length = Fintype.card L₀ := by
  simp only [layoutW,plus,inc,times,private_ok,cols_ok,inserted_ok,oldPins_ok,ids_length,
    Chip.Layout,Batch.guardedLength,Raw.Wires,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]

theorem fieldLen : (fieldIds w₀).list.length = P₀ := by
  change (ids (Trial.candidate ((ids u).list.length^8))).list.length = _
  simp

theorem cell_ok : (cellW a p.A w₀).list.length =
    Fintype.card (Check.Cell (q₀).r L₀) := by
  simp only [cellW,plus,inc,times,layout_ok,cols_ok,fieldLen,inserted_ok,ids_length,
    Check.Cell,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  rfl

theorem tapeW_ok : tapeW a p.A w₀ = ids (s₁).state.I.items.length := by
  have e : (w₀).fst = ids u := rfl
  simp only [tapeW,inc,plus,times,oldPins_ok,cell_ok s Q ok large H lbl,expo,e,ids_length]
  apply congrArg ids
  rw [Work.Index.size]
  change _ = Fintype.card (Rows.Tape u (Check.Cell (q₀).r L₀) s.state.P.J)
  simp only [Rows.Tape,Net.Bank.Tape,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin]

theorem fieldW_ok : fieldIds w₀ = ids (phy (available large).1).items.length := by
  letI : Fact (P₀).Prime := ⟨(Trial.found (available large).2.1).1⟩
  rw [Work.Index.size,ZMod.card]
  change ids (Trial.candidate ((ids u).list.length^8)) = _
  rw [ids_length]

end Next

end SharpFlow.Advice.Eliminate.GamePoly
