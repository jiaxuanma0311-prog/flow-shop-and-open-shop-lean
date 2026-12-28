import PadFive
import DecoderOrder
import GamePolyExec

namespace SharpFlow.Paper

open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers CurrentUpper.Charged SharpFlow.Advice.Eliminate
open FlowShop.Game.Projection.Bundle.Apply
open Wiring Wiring.Padding Literature
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 10000

variable {D NP : Class} {m : Native D} {machine : Rules m}
    {p : Parameters} {H : SharpFlow.Tests.Ports.Numbered.Provider} {U : Work.Provider p}
    {Q : Work.Build.Tables U} {ω M : ℝ}

/-- The contradiction uses ordinary deterministic polynomial-time
    algorithms producing schedules on the promised integer instances. -/
theorem flow_lower (std : Conventions machine NP) (hard : ThreeSAT m.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP)
    (ports : UniformWork.PortPoly.Routine m H)
    (dec : GamePoly.Decode.Canonical m Q) (ds : DS14) :
    Threshold.Explicit m := by
  apply Threshold.explicit_of_manuscript std.output
  apply from_rows std hard incl sep ports dec.routine ds
  intro a ok
  exact GamePoly.Execute.rows std.operations ports dec.routine ok

/-- Theorem 1, Corollary 1, Theorem 2, Corollary 2 and Theorem 3. -/
theorem verified (std : Conventions machine NP) (hard : ThreeSAT m.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP)
    (ports : UniformWork.PortPoly.Routine m H)
    (dec : GamePoly.Decode.Canonical m Q) (ds : DS14)
    (li : Solver ω M) (lo : 2 < ω) (hi : ω < 593/250) (pos : 0 ≤ M) :
    Results li m NP :=
  combine li lo hi pos hard incl sep (flow_lower std hard incl sep ports dec ds)

#print axioms verified
end SharpFlow.Paper
