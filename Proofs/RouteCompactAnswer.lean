import RouteCompact

namespace SharpFlow.Advice.Eliminate.Compact
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 2800000
variable {F : Formula} {x v : Bits} {k t b h z : ℕ} [Fact (t+1).Prime]
variable (g : Compact F x v k t b h z)
variable (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ a, g.M.game.valid y a)
variable {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
    [DecidableEq (Fin (4*z) → g.M.Y)]
variable
    (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
    (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
    (f : Tests.Family (t+1) Ω)

/-- This decision uses the elimination-built grid. No equality with a
    grid obtained by projecting along a different complement is assumed. -/
def test (u d : ℕ) (A : Algorithm) :=
  let m := g.billMachines p legal inner outer f
  let n := g.jobs p legal Ω Z U
  let matrix := (g.selectedRows p legal inner outer f).rendered
  decide ((4*d*512^2)*⌊A.time m n matrix⌋₊ ≤ u*(t+1)^3*volume m n (t+1))

theorem checked_query {cutoff u d a L : ℕ} {j : Scale} {A : Algorithm}
    (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (ispec : Spectral inner) (ospec : ∀ y, Spectral (outer y))
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hu : 0 < u) (ratio : u ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) u d f.size (t+1))
    (quality : Guarantees A j L u (denominator h z a d)) :
    Execution cutoff F x v k (g.test p legal inner outer f u d A) := by
  have mix (y) : letI : Nonempty (Tests.Incoming g.game y) := populated g.game y
      Walk.Mixing (Walk.transition (outer y)) (1/32) := by
    letI : Nonempty (Tests.Incoming g.game y) := populated g.game y
    exact mix13 _ ou (ospec y)
  let R := g.actual p legal inner outer f
  let n := g.jobs p legal Ω Z U
  let m := g.billMachines p legal inner outer f
  have jobsBound := g.count p legal seed iz ou
  have upper := (g.selectedRows p legal inner outer f).machine_bound jobsBound
  have par := Scale.mem j m n R.matrix
  have minScale := (R.common_scale upper _ par).1
  obtain ⟨out,approx⟩ := quality m n R.matrix R.hn R.n_le (large.trans minScale)
    (fun i hi => ⟨(R.restricted i hi).1,fun k _ => (R.restricted i hi).2 k⟩)
  unfold test
  rw [(g.emitted p legal inner outer f).1]
  refine Execution.large g.chain g.wires.wires legal g.enough g.ds p ?_
  refine Scheduled.mk (g.system p legal).linearTest inner outer f
    (g.system p legal).onto (mix13 _ iz ispec) mix big hu ratio bound
    jobsBound par (RealTimes.integral out) ?_
  intro y L run
  have q := approx _ _ (Tests.toReal run)
  have npos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) R.hn
  have mpos : 0 < m := npos.trans_le R.n_le
  have hc : 0 ≤ A.time m n R.matrix := (add_nonneg (out.nonneg _ _ mpos npos)
    (Nat.cast_nonneg _)).trans (out.cap _ _ mpos npos)
  unfold denominator at q
  exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _)).trans q

end
end SharpFlow.Advice.Eliminate.Compact
#print axioms SharpFlow.Advice.Eliminate.Compact.checked_query
