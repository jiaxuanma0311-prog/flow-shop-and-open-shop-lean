import T2.SchedGrid
import T2.SchedGap
import UniformWorkGame

namespace FinalT2
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring UniformWork
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 8600
set_option exponentiation.threshold 6000

variable {p : Parameters} {i k a z d : ℕ} {F : Formula} {x v : Bits}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {U : Work.Provider p}
    [Fact (i+2).Prime]
    (r : Work.Build.Result H U F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

def mExponent (p : Parameters) (a z : ℕ) :=
  Compact.exponent (overhead a p.A) z (seedFactor depth alphabet) + 4

include prime in
theorem entries_gap
    (passed : (Legal.program 36 (EndGame.wires r)).ok = true)
    (u : Wiring.Paths i) (tab : MatrixWork.PathTable) (realizes : MatrixWork.Realizes tab u)
    (fd : 1 ≤ d) (large : 512 ≤ i+2)
    (paths : ∀ e, e < i+2 → Window.PathBound (u.path e) 1 d u.size (i+2)) :
    ∃ (n : ℕ) (c : Choices n (i+2)) (full : c.fullSpectrum),
      CellScan.program (.pair (encPaths tab) (EndGame.entries r prime u passed)) = encChoices c ∧
      4^(i+2) ≤ n ∧ c.count ≤ 2^(mExponent p a z * (i+2)) ∧
      (Sat (predicate F x v k) → ∃ y, RealTimes.Rectangular (c.routes full).matrix y c.count n
        (RoundGrid.duration c.count n (i+2) : ℕ) ∧
        RoundGrid.duration c.count n (i+2) ≤ 5*(i+2)^2 * volume c.count n (i+2)) ∧
      (¬ Sat (predicate F x v k) → ∀ y C,
        RealTimes.Rectangular (c.routes full).matrix y c.count n C →
        (cutNumerator 1 (i+2) (volume c.count n (i+2)) : ℝ) < (cutDenominator d : ℝ)*C) := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  let g := r.compact
  let s := r.source.state
  let legal := Terminal.verified (p:=p) r.compact r.source.state r.source.masks prime passed
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let o := showOrder g s r.source.masks legal
  let table := o.build H u
  have walks := o.spectral H u
  have sizes := (finish g s).count (numberedPorts g s) legal (cardinal i)
      (Z:=MatrixWork.Port) (U:=MatrixWork.Port) (Fintype.card_fin _) (Fintype.card_fin _)
  have jobsBound := table.size.le.trans sizes
  refine ⟨table.count,table.choices,table.spectrum,?_,jobs_lower table,
    table.choices.machine_bound jobsBound,?_,?_⟩
  · change CellScan.program (.pair (encPaths tab) (sourceCells table)) = _
    apply CellScan.program_eq table.choices (fun j l k => (table.sample j l k).2.val)
    intro j l k b hb
    have lt : table.level j l k < i+2 := ZMod.val_lt _
    change b < 4^(i+2-table.level j l k) at hb
    change MatrixWork.fetch tab (table.level j l k) (table.sample j l k).2.val b =
      some (MatrixWork.pathAt table.paths (table.level j l k) (table.sample j l k).2 b)
    rw [MatrixWork.pathAt,dif_pos hb]
    exact realizes _ lt (table.sample j l k).2 ⟨b,hb⟩
  · intro yes
    obtain ⟨layout⟩ := table.complete (SharpFlow.Advice.Eliminate.labels
      (finish g s).chain.built (finish g s).wires.wires (numberedPorts g s) legal yes)
    have enoughJobs : 16 ≤ table.count :=
      (by decide : 16 ≤ 4^2).trans
        ((Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ i+2)).trans (jobs_lower table))
    obtain ⟨y,run,cost⟩ := RoundGrid.feasible layout enoughJobs
    exact ⟨_,Tests.toReal run,cost⟩
  · intro no
    exact sound_real table (repeated_no (finish g s).chain.built legal (finish g s).enough
      (finish g s).ds no) walks.1 walks.2 large (by decide : 0 < 1) fd paths

include prime in
theorem failed_unsat (failed : ¬ (Legal.program 36 (EndGame.wires r)).ok = true) :
    ¬ Sat (predicate F x v k) := by
  letI := r.source.eqI
  unfold EndGame.wires at failed
  rw [admit_eval r.compact r.source.state r.source.masks prime] at failed
  have bad := mt (left_ok r.compact r.source.state r.source.masks prime).1.mpr failed
  intro yes
  obtain ⟨a,_,ok,_⟩ := r.compact.chain.built.separates.1 yes
  exact bad (fun y => ⟨a y,ok y⟩)

#print axioms entries_gap
#print axioms failed_unsat
end
end FinalT2
