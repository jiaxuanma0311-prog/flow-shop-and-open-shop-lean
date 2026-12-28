import PadEliminate
import OrbitPolyMain
import TerminalOpt
import RouteMatchingSolverRational

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec
open UniformWork.PortPoly
set_option synthInstance.maxSize 8100
set_option exponentiation.threshold 10000
noncomputable section

variable {NP : Class} {M : Rules m}
    {p : Parameters} {a z d L : ℕ} (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)
    {A : Algorithm} {j : Scale} {R : Quote.Solver} {c : ℕ}

theorem reduction_covers (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d)) :
    covers (fun s => (paidAction H Q ds ok hz d L R s).1) := by
  intro F x v k w
  dsimp only
  intro good
  rw [paid_eq]
  exact action_spec H Q ds ok hz matchTime time fit quality good

include ds hz in
/-- A single program for the game update supplies both the gates and
    the cells. The proof needs no uniform generation of SAT search circuits. -/
theorem threshold_if_update {C e : ℕ} {approx : Quote.Dense → Quote.Rational.Answer}
    (std : Conventions M NP) (hard : ThreeSAT m.standard NP) (incl : D ⊆ NP)
    (sep : D ≠ NP) (gen : Routine m H)
    {f : W → W} (step : GamePoly.Loop.UpdateExact H Q f ok) (hf : m.poly f)
    (start : Quote.Plan) (budget : Quote.Rational.OutputBound approx C e)
    (alg : RationalProgram m approx) (pos : Positive approx)
    (fit : Fits 501 100 d) (feasible : Feasible (Quote.Rational.physical approx start))
    (scale : Scale) (N : ℕ) :
    Threshold.Violation (Quote.Rational.physical approx start) scale N (1/(Den p a z d:ℝ)) := by
  have dn : 0 < Den p a z d :=
    positive_denominator _ _ _ _ (by have := fit.1; omega)
  by_cases quality : Guarantees (Quote.Rational.physical approx start) scale (2*N) 1 (Den p a z d)
  · obtain ⟨matched,fast⟩ := Quote.Rational.from_dense start budget pos
    have spec := reduction_covers H Q ds ok hz matched fast fit quality
    have prog := OrbitPoly.paid_program H Q ds ok hz step std.operations gen hf alg pos d (2*N)
    exact (sep (eliminate std hard incl prog spec)).elim
  exact Threshold.ratio (one_div_pos.mpr (Nat.cast_pos.mpr dn)) (bad_input feasible dn quality)

#print axioms threshold_if_update
end
end SharpFlow.Advice.Eliminate.Wiring.Padding
