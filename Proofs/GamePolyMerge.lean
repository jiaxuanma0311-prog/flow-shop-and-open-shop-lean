import GamePolyCellParts
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Next
set_option quotPrecheck false
set_option maxHeartbeats 1350000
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
local notation "T₀" => Work.Index.tape (r:=(q₀).r) (d₀).query i₀ s.state.J
local notation "C₀" => Work.Index.cells (r:=(q₀).r) (d₀).query i₀

def bodyNet (g : W → W) (y : s.state.P.I × (d₀).D.R) (e : M.E) : Prop :=
  letI := (q₀).eqJ
  letI := s.eqJ
  letI : DecidableEq (q₀).gates.I := inferInstanceAs (DecidableEq L₀)
  Sparse.Lists ((q₀).gates.localCheck.machineDirect (available large).1 e y)
    (addr C₀) (g (.pair (.pair w₀ (seedName s (E:=E) ok large y)) (edgeId s e)))

theorem merge_ok (g : W → W) (x : (s.state.P.I × (d₀).D.R) × M.Y)
    (h : ∀ e, bodyNet s Q ok large H lbl g x.1 e) :
    merged a p.A g (.pair w₀ (leftName s (E:=E) ok large x)) =
      gateTable (s₁).state.I ((s₁).masks x) := by
  letI := (q₀).eqJ
  letI := s.eqJ
  letI : DecidableEq (q₀).gates.I := inferInstanceAs (DecidableEq L₀)
  letI := s.eqE
  letI := s.eqY
  let B := ((q₀).gates.localCheck.rowDirect (available large).1).bank
    (s.state.order.address old) x
  let row := fun e => g (.pair (.pair w₀ (seedName s (E:=E) ok large x.1)) e)
  let acts := useRow w₀ (leftName s (E:=E) ok large x)
  let flag := rowFlag a p.A w₀
  let code := addr T₀
  have hs (e : M.E) (k : s.state.P.J) (t : W) :
      t = rowWire a p.A w₀ (edgeId s e) (addr s.state.J k) ↔
        ∃ x, B.wire e x k ∧ t = W.pair (code (B.loc e x)) (code (FlowShop.Game.Projection.Net.Bank.shared k)) := by
    rw [rowWire_ok s Q ok large H old lbl e k]
    constructor
    · intro h
      exact ⟨_,rfl,h⟩
    · rintro ⟨v,p,q⟩
      change v = _ at p
      subst v
      exact q
  have edges : covers (w₀).snd.fst.fst.fst (edgeId s) := by
    change covers (ids s.state.order.E.items.length) _
    rw [ids_addr]
    exact tab_covers _ _
  have pins : covers (oldPins w₀) (addr s.state.J) := by
    change covers (ids s.state.J.items.length) _
    rw [ids_addr]
    exact tab_covers _ _
  have cert := bank_ok B (te:=code) (fe:=addr C₀)
    (yes:=acts) (flag:=flag) (row:=row) (wire:=rowWire a p.A w₀) (addr:=rowAddr a p.A w₀)
    edges pins (active_ok s Q ok large lbl x) (flag_ok s Q ok large H old lbl)
    (fun e => h e) hs (rowAddr_ok s Q ok large H old lbl)
  have inj : Function.Injective code := fun _ _ ht => (addr_eq _ _ _).mp ht
  have hh := dense_ok T₀ ((s₁).masks x) inj cert
  rw [←ids_addr] at hh
  have sz : tapeW a p.A w₀ = ids (T₀).items.length := tapeW_ok s Q ok large H old lbl
  rw [←sz] at hh
  exact hh

end Next

end SharpFlow.Advice.Eliminate.GamePoly
