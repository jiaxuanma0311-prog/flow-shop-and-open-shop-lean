import T2.SchedGrid
import T2.Assembler
namespace FinalT2.Flexible
open SharpFlow.RoutePoly SharpFlow.Advice.Eliminate.OrbitPoly
open SharpFlow.Advice.Eliminate.UniformWork.PortPoly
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


variable {D : Class} {M : Native D} {N c : ℕ}
variable {p : Parameters} {i k a z d : ℕ} {F : Formula} {x v : Bits}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {U : Work.Provider p}
    [Fact (i+2).Prime]
    (r : Work.Build.Result H U F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

section
variable {h : ℕ} (g : Compact F x v k (i+1) a h z)
  (port : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
  [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
  [DecidableEq (Fin (4*z) → g.M.Y)] [DecidableEq (Fin (4*z) → g.M.E)]
  {Ω : Type} (o : MatrixWork.Order g.game (g.enc port legal) Ω)

theorem matrix_core (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (ei : (Fin (4*z) → g.M.E) → W) (li : (Fin (4*z) → g.M.X) → W) (ri : (Fin (4*z) → g.M.Y) → W)
    (he : Function.Injective ei) (hl : Function.Injective li) (hr : Function.Injective ri)
    (u : Tests.Family (i+2) (Fin N)) (nonempty : 0 < N)
    (seedSize : N ≤ 2^(c*(i+2))) (w : W) (index : i = Prime.row w.list.length)
    (tab : MatrixWork.PathTable) (realizes : MatrixWork.Realizes tab u)
    (frame : W)
    (ordered : Gate.Ordered o.tape)
    (packed : lift a z (clock w) frame = LiftPoly.packet o ei li ri)
    (fd : 1 ≤ d) (large : 512 ≤ i+2)
    (paths : ∀ e, e < i+2 → Window.PathBound (u.path e) 1 d u.size (i+2)) :
    ∃ (n : ℕ) (aPlan : Choices n (i+2)) (full : aPlan.fullSpectrum),
      produce H a h z c w frame
        (pathWord N u.size tab) = encChoices aPlan ∧
      4^(i+2) ≤ n ∧ aPlan.count ≤ 2^((Compact.exponent h z c + 4) * (i+2)) ∧
      (Sat (predicate F x v k) → ∃ y, RealTimes.Rectangular (aPlan.routes full).matrix y aPlan.count n
        (RoundGrid.duration aPlan.count n (i+2) : ℕ) ∧
        RoundGrid.duration aPlan.count n (i+2) ≤ 5*(i+2)^2 * volume aPlan.count n (i+2)) ∧
      (¬ Sat (predicate F x v k) → ∀ y C,
        RealTimes.Rectangular (aPlan.routes full).matrix y aPlan.count n C →
        (cutNumerator 1 (i+2) (volume aPlan.count n (i+2)) : ℝ) < (cutDenominator d : ℝ)*C) := by
  letI : NeZero N := ⟨nonempty.ne'⟩
  let o2 := resize o N
  have pack : lift a z (clock w) frame = LiftPoly.packet o2 ei li ri :=
    packed.trans (resize_packet o N ei li ri).symm
  let table := o2.build H u
  have walks := o2.spectral H u
  have lim : Fintype.card (Fin N) ≤ 2^(c*(i+2)) := by rwa [Fintype.card_fin]
  have sizes := g.count port legal lim
      (Z:=MatrixWork.Port) (U:=MatrixWork.Port) (Fintype.card_fin _) (Fintype.card_fin _)
  have jobsBound := table.size.le.trans sizes
  have emitted := emit_order (a:=a) (z:=z) (c:=c) (h:=h) o2 ei li ri H u he hl hr ordered
    w frame tab (congrArg (·+1) index) (ids_eq N) pack
    (from_prime (congrArg (· + 2) index) jobsBound)
  refine ⟨table.count,table.choices,table.spectrum,?_,jobs_lower table,
    table.choices.machine_bound jobsBound,?_,?_⟩
  · rw [emitted]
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
      g.chain.built g.wires.wires port legal yes)
    have enoughJobs : 16 ≤ table.count :=
      (by decide : 16 ≤ 4^2).trans
        ((Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ i+2)).trans (jobs_lower table))
    obtain ⟨y,run,cost⟩ := RoundGrid.feasible layout enoughJobs
    exact ⟨_,Tests.toReal run,cost⟩
  · intro no
    exact sound_real table (repeated_no g.chain.built legal g.enough
      g.ds no) walks.1 walks.2 large (by decide : 0 < 1) fd paths


end

theorem matrix_from_source
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (src : Work.Build.Source g.M (2*g.w) a) (legal : ∀ y, ∃ l, g.M.game.valid y l)
    (u : Tests.Family (i+2) (Fin N)) (nonempty : 0 < N)
    (seedSize : N ≤ 2^(c*(i+2))) (w : W) (index : i = Prime.row w.list.length)
    (tab : MatrixWork.PathTable) (realizes : MatrixWork.Realizes tab u)
    (fd : 1 ≤ d) (large : 512 ≤ i+2)
    (paths : ∀ e, e < i+2 → Window.PathBound (u.path e) 1 d u.size (i+2)) :
    ∃ (n : ℕ) (aPlan : Choices n (i+2)) (full : aPlan.fullSpectrum),
      produce H a (overhead a p.A) z c w (GamePoly.Loop.frame src)
        (pathWord N u.size tab) = encChoices aPlan ∧
      4^(i+2) ≤ n ∧ aPlan.count ≤ 2^(exponent p a z c * (i+2)) ∧
      (Sat (predicate F x v k) → ∃ y, RealTimes.Rectangular (aPlan.routes full).matrix y aPlan.count n
        (RoundGrid.duration aPlan.count n (i+2) : ℕ) ∧
        RoundGrid.duration aPlan.count n (i+2) ≤ 5*(i+2)^2 * volume aPlan.count n (i+2)) ∧
      (¬ Sat (predicate F x v k) → ∀ y C,
        RealTimes.Rectangular (aPlan.routes full).matrix y aPlan.count n C →
        (cutNumerator 1 (i+2) (volume aPlan.count n (i+2)) : ℝ) < (cutDenominator d : ℝ)*C) := by
  letI := src.eqE
  letI := src.eqX
  letI := src.eqY
  letI := src.eqI
  letI := src.eqJ
  let s := src.state
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)

  letI : DecidableEq (finish g s).Tape := fun a b => LinearOrder.toDecidableEq a b
  let o := showOrder g s src.masks legal
  exact matrix_core (finish g s) (numberedPorts g s) legal o H
    (LiftPoly.edgeID g src) (LiftPoly.leftID g src) (LiftPoly.rightID g src)
    (LiftPoly.edgeID_inj g src) (LiftPoly.leftID_inj g src)
    (LiftPoly.rightID_inj g src) u nonempty seedSize w index tab realizes
    (GamePoly.Loop.frame src) (LiftPoly.ordered g src legal)
    (by rw [lift,dimension_ok g src w index]; exact LiftPoly.ready g src legal) fd large paths

include prime in
theorem matrix_gap
    (passed : (Legal.program 36 (EndGame.wires r)).ok = true)
    (u : Tests.Family (i+2) (Fin N)) (nonempty : 0 < N)
    (seedSize : N ≤ 2^(c*(i+2))) (w : W) (index : i = Prime.row w.list.length)
    (tab : MatrixWork.PathTable) (realizes : MatrixWork.Realizes tab u)
    (fd : 1 ≤ d) (large : 512 ≤ i+2)
    (paths : ∀ e, e < i+2 → Window.PathBound (u.path e) 1 d u.size (i+2)) :
    ∃ (n : ℕ) (aPlan : Choices n (i+2)) (full : aPlan.fullSpectrum),
      produce H a (overhead a p.A) z c w (GamePoly.Loop.frame r.source)
        (pathWord N u.size tab) = encChoices aPlan ∧
      4^(i+2) ≤ n ∧ aPlan.count ≤ 2^(exponent p a z c * (i+2)) ∧
      (Sat (predicate F x v k) → ∃ y, RealTimes.Rectangular (aPlan.routes full).matrix y aPlan.count n
        (RoundGrid.duration aPlan.count n (i+2) : ℕ) ∧
        RoundGrid.duration aPlan.count n (i+2) ≤ 5*(i+2)^2 * volume aPlan.count n (i+2)) ∧
      (¬ Sat (predicate F x v k) → ∀ y C,
        RealTimes.Rectangular (aPlan.routes full).matrix y aPlan.count n C →
        (cutNumerator 1 (i+2) (volume aPlan.count n (i+2)) : ℝ) < (cutDenominator d : ℝ)*C) := by
  letI := r.source.eqI
  letI := r.source.eqE
  letI := r.source.eqX
  letI := r.source.eqY
  exact matrix_from_source (p:=p) H r.compact r.source
    (Terminal.verified (p:=p) r.compact r.source.state r.source.masks prime passed)
    u nonempty seedSize w index tab realizes fd large paths

#print axioms matrix_core
#print axioms matrix_gap
end
end FinalT2.Flexible
