import T2.Gaps
import PadThreshold
import GamePolyExec
import DecoderOrder

namespace FinalT2.Results
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring Wiring.Threshold Wiring.Padding Closing Closing.FromSAT
open FlowShop.Game.Projection.Bundle.Apply Literature
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 11000

variable {D NP : Class} {M : Native D} {rules : Rules M}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {p : Parameters}
    {E : Work.Provider p} {Q : Work.Build.Tables E}

/-- A uniform proof of the statements. Parameter choices precede
the polynomial algorithm and all three cutoffs. -/
theorem all (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) : Explicit M := by
  apply explicit_of_manuscript std.output
  apply manuscript M p
  intro a z d fit hz bound approx C e start budget alg pos feasible scale N
  obtain ⟨g,hg,row⟩ := GamePoly.Execute.rows std.operations ports dec.routine fit
  have poly := GamePoly.Next.update_poly std.operations ports dec.routine a hg
  exact threshold_if_update H Q ds fit hz std source incl sep ports (GamePoly.Next.update_ok dec.routine row) poly
    start budget alg pos bound feasible scale N

theorem theorem2 (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ c : ℝ, 0 < c ∧ ∀ start, ExplicitProgram M start → HardAt start .machines c := by
  obtain ⟨c,h,all⟩ := all std source incl sep ports dec ds
  exact ⟨c,h,fun start alg => (all start alg).1⟩

theorem corollary2 (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ c : ℝ, 0 < c ∧ ∀ start, ExplicitProgram M start →
      HardAt start .lengths c ∧ HardAt start .variation c := by
  obtain ⟨c,h,all⟩ := all std source incl sep ports dec ds
  exact ⟨c,h,fun start alg => (all start alg).2⟩

#print axioms all
#print axioms theorem2
#print axioms corollary2
end FinalT2.Results
