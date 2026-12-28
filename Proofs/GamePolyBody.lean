import GamePolyMerge
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Next
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 12000

variable {L : Class} {m : Native L} {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {p : Parameters} {E : Work.Provider p} {Q : Tables E}
    {a : ℕ} {g : W → W}

def BodyExact (H : SharpFlow.Tests.Ports.Numbered.Provider) (Q : Tables E)
    (ok : p.Fits a) (g : W → W) : Prop :=
  ∀ {M : Bundle} {u : ℕ} (s : Source M (u^8) a) (large : minimum p a ≤ u)
    (lbl : (decoder s (E:=E) ok large).D.Z ↪ W)
    (y : s.state.P.I × (decoder s (E:=E) ok large).D.R) (e : M.E),
    bodyNet s Q ok large H lbl g y e

theorem row_from_body {ok : p.Fits a} (h : BodyExact H Q ok g) :
    RowExact H Q ok (merged a p.A g) := by
  intro M u s large old lbl x
  exact merge_ok s Q ok large H old lbl g x (h s large lbl x.1)

theorem step_from_body (r : Decode.Routine m Q) {ok : p.Fits a} (h : BodyExact H Q ok g) :
    Loop.UpdateExact H Q (update H a p.A r.raw (merged a p.A g)) ok :=
  update_ok r (row_from_body h)

end Next

end SharpFlow.Advice.Eliminate.GamePoly
