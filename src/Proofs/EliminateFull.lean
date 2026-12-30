import EliminateSize
import RouteSpectral

namespace SharpFlow.Advice
namespace Eliminate

open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests

set_option synthInstance.maxSize 1600

/-- A base game reached by the local reduction, before repetition. -/
structure Compact (F : Formula) (x v : Bits) (k t b h z : ℕ) [Fact (t+1).Prime] where
  M : Bundle
  w : ℕ
  top : ℕ
  wires : M.Verifier (t+1) (2*w) b
  tiny : ((2*w)^(32*b))^16 ≤ t+1
  scale : 16 ≤ 2*w
  enough : t+1 ≤ w^z
  chain : Bounded (predicate F x v k) M.game top (2*w) b h
  ceiling : top ≤ (F.input x v k).length^8
  size : (F.input x v k).length ≤ 2^(t+1)
  ds : M.game.RepetitionAt z

namespace Compact
variable {F : Formula} {x v : Bits} {k t b h z : ℕ} [Fact (t+1).Prime]

theorem vars (F : Formula) (x v : Bits) (k : ℕ) :
    Fintype.card (Fin (k+1)) ≤ (F.input x v k).length := by
  rw [Fintype.card_fin,input_length,Formula.q]
  omega

/-- The initial predicate is the actual gate-constraint query. -/
theorem build (F : Formula) (x v : Bits) (k : ℕ)
    (hb : 10 ≤ b) (exp : 25 + 8*b ≤ 6*h)
    (hz : 1024*b ≤ z) (large : 8^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1))
    {Ready : Bundle → ℕ → Prop}
    (init : ∀ l, (F.input x v k).length ≤ l → Ready (Bundle.base (predicate F x v k)) l)
    (make : Bundle.LocalConstruction Ready b h)
    (finish : ∀ (M : Bundle) (u : ℕ), Ready M u → M.game.LocalSizes u b →
       Nonempty (M.Verifier (t+1) u b))
    (ds : ∀ M : Bundle, M.game.RepetitionAt z) :
    Nonempty (Compact F x v k t b h z) := by
  obtain ⟨w,hw,_,hu,size⟩ := choose_scale hb hz large
  have hN : 2*w ≤ (F.input x v k).length := calc
    2*w ≤ (2*w)^(32*b) := Nat.le_self_pow (by omega) _
    _ ≤ ((2*w)^(32*b))^16 := Nat.le_self_pow (by decide) _
    _ ≤ _ := size.trans lo
  obtain ⟨j,hj,topSize⟩ := largest_scale (by omega : 2 ≤ 2*w) hN
  obtain ⟨M,rdy,c⟩ := Bundle.descend make exp hu j (init _ hj)
    (Bounded.start (predicate F x v k) (by omega) hb ((vars F x v k).trans hj))
  obtain ⟨B⟩ := finish M _ rdy c.sizes
  exact ⟨⟨M,w,_,B,size,hu,hw,c,topSize,hi,ds M⟩⟩

variable (g : Compact F x v k t b h z)

abbrev D := (2*g.w)^(32*b)

theorem ports : Nonempty (g.M.game.Ports g.D) :=
  g.M.game.ports_exist g.chain.sizes.1 (fun y =>
    (g.chain.sizes.2 y).trans (Nat.pow_le_pow_right g.chain.positive
      (by have := g.chain.large; omega)))

theorem illegal {cutoff : ℕ} (bad : ¬ ∀ y, ∃ a, g.M.game.valid y a) :
    Execution cutoff F x v k false := .reject g.chain.built bad

noncomputable section

abbrev game := g.M.game.parallel (4*z)
abbrev Tape := LocalWires.Tape (4*z) g.D g.wires.I
abbrev Readout := LocalWires.Readout (4*z) g.D g.wires.I g.wires.J

variable (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ a, g.M.game.valid y a)
abbrev enc : g.game.Encoding (ZMod (t+1)) g.Tape g.Readout :=
  g.wires.wires.joint p (4*z) legal

variable {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
    [DecidableEq (Fin (4*z) → g.M.Y)]

abbrev First := Start g.game (g.enc p legal)
abbrev Letter (y : Fin (4*z) → g.M.Y) (Ω Z : Type) :=
  Base g.game (g.enc p legal) y × Paths (g.First p legal × Ω) Z t

variable
    (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
    (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
    (f : Tests.Family (t+1) Ω)

abbrev jobs (Ω Z U : Type) [Fintype Ω] [Fintype Z] [Fintype U] :=
  Fintype.card (Job g.game (g.enc p legal) (g.First p legal) Ω Z U)

abbrev machines := (selected g.game (g.enc p legal) (maps g.game (g.enc p legal))
  inner outer f).count

abbrev matrix := (reduction g.game (g.enc p legal) (maps g.game (g.enc p legal))
  inner outer f).matrix

def exponent (h z a : ℕ) := (1+8*h)*(4*z)+(8+(cells z)^2)+a+26

omit [Nonempty Ω] [Nonempty Z] [Nonempty U] in
theorem count {a : ℕ} (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13) :
    g.jobs p legal Ω Z U ≤ 2^(exponent h z a*(t+1)) := by
  have pos : 1 ≤ g.D := one_le_pow₀ (by have := g.scale; omega)
  have e := g.chain.repeated_edges z g.ceiling (vars F x v k)
  have port : Fintype.card Z * Fintype.card U ≤ 2^26 := by rw [iz,ou];decide
  exact final_count g.wires rfl legal p pos g.tiny e g.size seed port

set_option maxHeartbeats 2000000 in
theorem answer {cutoff u d a j : ℕ} (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (ispec : Spectral inner)
    (ospec : ∀ y, Spectral (outer y))
    (big : 512 ≤ t+1) (hu : 0 < u) (ratio : u ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) u d f.size (t+1))
    {s : ℕ → ℕ → ℝ} {C : ℝ}
    (param : let r := g.matrix p legal inner outer f
             let m := g.machines p legal inner outer f
             let n := g.jobs p legal Ω Z U
             j ∈ ({height r m n, Nat.log 2 (variation r m n + 2), Nat.log 2 m} : Finset ℕ))
    (out : RealTimes.Rectangular (g.matrix p legal inner outer f) s
      (g.machines p legal inner outer f) (g.jobs p legal Ω Z U) C)
    (approx : ∀ y L, RealTimes.Rectangular (g.matrix p legal inner outer f) y
      (g.machines p legal inner outer f) (g.jobs p legal Ω Z U) L →
      ((5*(exponent h z a+4+2)*(4*d*512^2):ℕ):ℝ)*C ≤ ((u*(j+1):ℕ):ℝ)*L) :
    Execution cutoff F x v k (decide ((4*d*512^2)*⌊C⌋₊ ≤ u*(t+1)^3*
      volume (g.machines p legal inner outer f) (g.jobs p legal Ω Z U) (t+1))) := by
  have mix (y) : letI : Nonempty (Tests.Incoming g.game y) := populated g.game y
      Walk.Mixing (Walk.transition (outer y)) (1/32) := by
    letI : Nonempty (Tests.Incoming g.game y) := populated g.game y
    exact mix13 _ ou (ospec y)
  refine Execution.large g.chain g.wires.wires legal g.enough g.ds p ?_
  refine Scheduled.mk (maps g.game (g.enc p legal)) inner outer f
    (maps_onto g.game (g.enc p legal)) (mix13 _ iz ispec) mix big hu ratio bound
    (g.count p legal seed iz ou) param (RealTimes.integral out) ?_
  intro y L run
  have q := approx _ _ (Tests.toReal run)
  let r := reduction g.game (g.enc p legal) (maps g.game (g.enc p legal)) inner outer f
  have npos : 0 < g.jobs p legal Ω Z U := Nat.lt_of_lt_of_le (by decide : 0 < 2) r.hn
  have mpos : 0 < g.machines p legal inner outer f := npos.trans_le r.n_le
  have hc : 0 ≤ C := (add_nonneg (out.nonneg _ _ mpos npos) (Nat.cast_nonneg _)).trans
    (out.cap _ _ mpos npos)
  exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _)).trans q

end
end Compact

end Eliminate
end SharpFlow.Advice

