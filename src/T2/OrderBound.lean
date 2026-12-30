import T2.ExplicitOrder
import T2.OrderMain
import T2.RankFinal
import T2.Together
namespace FinalT2
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring Wiring.Threshold Wiring.Padding
open FlowShop.Game.Projection.Bundle.Apply Literature
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 11000

/-- It suffices for the scheduler's output to make the ordering of two
jobs on one machine accessible in polynomial time, even for real starts. -/
theorem ordinal {D NP : Class} {M : Native D} {rules : Rules M}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {p : Parameters}
    {E : Work.Provider p} {Q : Work.Build.Tables E}
    (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ (c : ℝ) (b : ℕ), 0 < c ∧ ∀ start, Comparisons.Output M start →
      HardAt start .machines c ∧ HardAt start .lengths c ∧ HardAt start .variation c ∧
      FinalT2.Uniform.Detailed start c b := by
  obtain ⟨c,b,h,all⟩ := Results.detailed std source incl sep ports dec ds
  refine ⟨c,b,h,?_⟩
  intro start given
  obtain ⟨program,rows,dominates⟩ := Comparisons.compare_schedule given
  have normalized : ExplicitProgram M (Comparisons.earlier start) :=
    Rank.explicit std.operations _ program rows
  have full := Comparisons.transfer dominates (all _ normalized)
  exact ⟨separate full.together _,separate full.together _,separate full.together _,full⟩

#print axioms ordinal
end FinalT2
