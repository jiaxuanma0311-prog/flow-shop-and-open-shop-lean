import GamePolyFit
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
set_option maxHeartbeats 1400000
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
variable (e : M.E) (i : s.state.P.I) (ρ : (decoder s (E:=E) ok large).D.R)
local notation "x₀" => M.game.left e
local notation "z₀" => W.pair (.pair w₀ (seedName s (E:=E) ok large (i,ρ))) (edgeId s e)
local notation "c₀" => (b₀).chip d₀ (available large).2.1 ok.1 (v₀).key x₀ (⟨e,rfl⟩,i) ρ

theorem plug (g : W → W)
    (guard : letI := s.eqX
             letI := s.eqJ
             letI := s.eqS
             Lists (c₀).net (fun x => W.nat x.val) (g (Extend.inputData z₀))) :
    bodyNet s Q ok large H lbl (checked a p.A (Extend.program a p.A g)) (i,ρ) e := by
  letI := s.eqX
  letI := s.eqJ
  letI := s.eqS
  letI := (d₀).eqJ
  have h := Extend.circuit_ok c₀ (d₀).query s.state.J
    (Extend.fit_ok s Q ok large lbl e i ρ) guard
  exact checked_ok s Q ok large H lbl (Extend.program a p.A g) (i,ρ) e h

end Next

end SharpFlow.Advice.Eliminate.GamePoly
