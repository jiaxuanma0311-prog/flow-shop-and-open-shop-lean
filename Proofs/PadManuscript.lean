import PadThreshold
import GamePolyClose
import TailParamsMain

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec UniformWork.PortPoly
set_option synthInstance.maxSize 9200
set_option exponentiation.threshold 10000
noncomputable section

variable {NP : Class} {M : Rules m} {p : Parameters}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {U : Work.Provider p}
    {Q : Work.Build.Tables U}

theorem from_updates (std : Conventions M NP)
    (hard : ThreeSAT m.standard NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    (gen : Routine m H) (ds : DS14)
    (update : ∀ {a}, ∀ ok : p.Fits a,
      ∃ f, m.poly f ∧ GamePoly.Loop.UpdateExact H Q f ok) :
    Threshold.Manuscript m := by
  apply Threshold.manuscript m p
  intro a z d ok hz fit approx C e start budget alg pos feasible scale N
  obtain ⟨f,hf,step⟩ := update ok
  exact threshold_if_update H Q ds ok hz std hard incl sep gen step hf start budget alg pos
    fit feasible scale N

theorem from_rows (std : Conventions M NP)
    (hard : ThreeSAT m.standard NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    (gen : Routine m H) (dec : GamePoly.Decode.Routine m Q) (ds : DS14)
    (rows : ∀ {a}, ∀ ok : p.Fits a,
      ∃ g, m.poly g ∧ GamePoly.Next.RowExact H Q ok g) :
    Threshold.Manuscript m := by
  apply from_updates (Q:=Q) std hard incl sep gen ds
  intro a ok
  obtain ⟨g,hg,row⟩ := rows ok
  exact ⟨_,GamePoly.Next.update_poly std.operations gen dec a hg,GamePoly.Next.update_ok dec row⟩

#print axioms from_rows
end
end SharpFlow.Advice.Eliminate.Wiring.Padding
