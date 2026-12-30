import T2.UniformTransfer
import T2.SchedEntries
import PadThreshold

/- A simultaneous statement. We only use a proposed performance guarantee
on actual route matrices, at all sufficiently large prime indices. -/
namespace FinalT2.Uniform
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open MatrixWork
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 7900
open FlowShop.Compose

/-- Use the grid witness for every accepting SAT query. -/
private theorem grid_reply {F : Formula} {x v : Bits} {k : ℕ}
    {m n P b g p d C : ℕ} {s : Grid} (r : Routes m n P)
      (hn : 16 ≤ n)
      (hm : m ≤ 2^(b*P))
      (param : g ∈ ({height r.matrix m n, Nat.log 2 (variation r.matrix m n + 2),
        Nat.log 2 m} : Finset ℕ))
      (_out : Schedule r.matrix s m n C)
      (approx : ∀ u T, Schedule r.matrix u m n T →
        (5*(b+2)*(4*d*512^2))*C ≤ p*(g+1)*T)
      (yes : Sat (predicate F x v k) → Nonempty (Routes.Layout r))
      (no : ¬ Sat (predicate F x v k) → p*P^3*volume m n P < (4*d*512^2)*C) :
    decide ((4*d*512^2)*C ≤ p*P^3*volume m n P) = true ↔
      ∃ z : Bits, z.length = k ∧ F.sat x (v++z) = true := by
    rw [decide_eq_true_eq,← predicate_iff]
    constructor
    · intro ok
      exact Classical.byContradiction (fun neg => (Nat.not_lt_of_ge ok) (no neg))
    · intro sat
      obtain ⟨z⟩ := yes sat
      obtain ⟨u,hu,le⟩ := RoundGrid.feasible z hn
      have up := (r.common_scale hm g param).2
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 5*(b+2))
      calc
        _ = (5*(b+2)*(4*d*512^2))*C := by rw [← Nat.mul_assoc]
        _ ≤ _ := approx u _ hu
        _ ≤ p*((b+2)*P)*(5*P^2*volume m n P) := Nat.mul_le_mul (Nat.mul_le_mul_left _ up) le
        _ = _ := by ring

section
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
variable [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] [Nonempty Ω]

variable [Fintype X] [Fintype S] [Nonempty S]
  (s : Source G B Ω)
  {a p d b h z L k : ℕ} {F : Formula} {x v : Bits}
  {A : Algorithm}

theorem route_reply
    (yes : Sat (predicate F x v k) → consistent G B)
    (no : ¬ Sat (predicate F x v k) → G.Sound (1 / ((t+1:ℕ):ℝ)^2))
    (jobsBound : s.count ≤ 2^(a*(t+1))) (si : Spectral s.inner)
    (so : ∀ y, Spectral (s.outer y))
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (s.paths.path e) p d s.paths.size (t+1))
    (quality : OnGenerated A L p (5*(a+4+2)*(4*d*512^2)) (a+4)) :
    s.data.query s.describes.valid p d A = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  let r := s.route
  let m := s.choices.count
  let n := s.count
  have upper := s.choices.machine_bound jobsBound
  have par := Scale.mem .machines m n r.matrix
  obtain ⟨out,approx⟩ := quality r large (jobs_lower s) upper
  rw [Indexed.query,s.describes.agree,s.grid,s.choices.roster_length]
  have hn : 16 ≤ s.count :=
    (by decide : 16 ≤ 4^2).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ t+1)).trans (jobs_lower s))
  refine grid_reply r hn upper par (RealTimes.integral out) ?_
    (fun sat => s.complete (yes sat))
    (fun neg => s.sound (no neg) si so big hp ratio bound (RealTimes.integral out))
  intro y T run
  have q := approx _ _ (Tests.toReal run)
  have npos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) r.hn
  have mpos : 0 < m := npos.trans_le r.n_le
  have hc : 0 ≤ A.time m n r.matrix := (add_nonneg (out.nonneg _ _ mpos npos)
    (Nat.cast_nonneg _)).trans (out.cap _ _ mpos npos)
  exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _)).trans q
end
section
variable {t a p d b h z L k : ℕ} [Fact (t+1).Prime] {F : Formula} {x v : Bits}
  {A : Algorithm}
  (g : Compact F x v k t b h z) (p₀ : g.M.game.Ports g.D)
  (legal : ∀ x, ∃ a, g.M.game.valid x a)
  {Ω : Type} [Fintype Ω] [Nonempty Ω]
  [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
  [DecidableEq (Fin (4*z) → g.M.Y)]
  [DecidableEq (Fin (4*z) → g.M.E)] [DecidableEq Ω]
  (o : Order g.game (g.enc p₀ legal) Ω)
  (H : Provider) (f : Family (t+1) Ω)

theorem uniform_reply
    (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) p d f.size (t+1))
    (quality : OnGenerated A L p (denominator h z a d) (Compact.exponent h z a+4)) :
    let s := o.build H f
    s.data.query s.describes.valid p d A = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  intro s
  have sizes := g.count p₀ legal seed (Z:=MatrixWork.Port) (U:=MatrixWork.Port) (Fintype.card_fin _) (Fintype.card_fin _)
  have jobsBound : s.count ≤ 2^(Compact.exponent h z a*(t+1)) := s.size.le.trans sizes
  have walks := o.spectral H f
  exact route_reply (a:=Compact.exponent h z a) (p:=p) (d:=d) s (labels g.chain.built g.wires.wires p₀ legal)
    (repeated_no g.chain.built legal g.enough g.ds)
    jobsBound walks.1 walks.2 big large hp ratio bound quality
end
#print axioms uniform_reply
end FinalT2.Uniform
