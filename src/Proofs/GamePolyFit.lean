import GamePolyExtData
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse Next
namespace Extend
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 12000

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

local notation "i₀" => Work.Index.layout (Batch.guardedLength s.state.P d₀) d₁ (d₀).query s.state.J
local notation "b₀" => s.prepare v₀

theorem write_ok (y : s.state.P.J) :
    letI := s.eqJ
    Slots.get (writeTable w₀) (addr s.state.J y) =
      W.nat ((d₀).l + (idx s.state.J y + 1 + 1)) := by
  letI := s.eqJ
  have t : dimensions (w₀).snd = Decode.header d₀ := dims_ok s v₀ lbl _ _
  have e : offset w₀ = (d₀).l := by
    rw [offset,t]
    exact ids_length _
  have p : oldPins w₀ = ids s.state.J.items.length := rfl
  rw [writeTable,p,e,ids_addr,tab_list,List.map_map]
  exact get_tab s.state.J (fun z => W.nat ((d₀).l+(idx s.state.J z+1+1))) y

theorem read_fin {n : ℕ} (f : Fin n → W) (i : Fin n) :
    Slots.get (tab (Work.Index.fin n) f) (.nat i.val) = f i := by
  have t := get_tab (Work.Index.fin n) f i
  rw [addr,idx_fin] at t
  exact t

variable (e : M.E) (i : s.state.P.I) (ρ : (decoder s (E:=E) ok large).D.R)
local notation "x₀" => M.game.left e
local notation "z₀" => W.pair (.pair w₀ (seedName s (E:=E) ok large (i,ρ))) (edgeId s e)
local notation "c₀" => (b₀).chip d₀ (available large).2.1 ok.1 (v₀).key x₀ (⟨e,rfl⟩,i) ρ

theorem fit_ok :
    letI := s.eqX
    letI := s.eqJ
    letI := s.eqS
    letI := (d₀).eqJ
    Fit c₀ (d₀).query s.state.J (config a p.A z₀) := by
  letI := s.eqX
  letI := s.eqJ
  letI := s.eqS
  letI := (d₀).eqJ
  letI := (d₀).eqR
  let ht := (available large).2.1
  let V := (Work.Index.fin (Fintype.card (d₀).D.S)).via (d₀).number.symm
  let B := Build.retarget (b₀).coding (Build.adapt (v₀).key.canonical
    (((b₀).run d₀ ht ok.1 x₀).1.2 (⟨e,rfl⟩,i) ρ))
  let Y := (b₀).letters.prod Work.Index.bool
  have t : dimensions (w₀).snd = Decode.header d₀ := dims_ok s v₀ lbl _ _
  have r₀ : rowData z₀ = _ := row_ok s v₀ lbl ht ok.1 e i ρ
  have raw : (rowData z₀).snd.snd.fst =
      tab (d₀).query (fun j => tab (Work.Index.fin (d₁ + 1)) (fun y => .nat (B.read j y).val)) := by
    rw [r₀]
    rfl
  have a₀ : (rowData z₀).snd.fst = W.nat B.yes.val := by
    rw [r₀];rfl
  constructor
  · change inserted w₀ = _
    rw [inserted,t]
    rfl
  · rfl
  · change proofCols a p.A w₀ = _
    have q := cols_ok s Q ok large lbl
    simp only [proofCols,column,ids_length] at q
    exact congrArg ids q
  · change privateLen a p.A w₀ = W.nat (Batch.guardedLength s.state.P d₀)
    simp only [privateLen,Next.private_ok,inserted_ok,cols_ok,Batch.guardedLength,Raw.Wires,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  · intro x j
    change Slots.get (Slots.get (rowData z₀).snd.snd.fst (addr (d₀).query x)) (.nat j.val) = _
    rw [raw,get_tab,read_fin]
    exact congrArg W.nat (read_index B (d₀).query s.state.J Y V (v₀).key.good s.state.P.augmented x j).symm
  · exact a₀.trans (congrArg W.nat
      (yes_index B (d₀).query s.state.J Y V (v₀).key.good s.state.P.augmented).symm)
  · intro y
    exact (write_ok s Q ok large lbl y).trans (congrArg W.nat
      (write_index B (d₀).query s.state.J Y V (v₀).key.good s.state.P.augmented y).symm)

end Extend

end SharpFlow.Advice.Eliminate.GamePoly
