import MatrixWorkMain
import T2.SchedSound
namespace FinalT2
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
open MatrixWork

set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 6800

def windows (P : ℕ) := P / 2^18
def cutNumerator (p P V : ℕ) := p * P^2 * windows P * V
def cutDenominator (d : ℕ) := 48*d

variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
  [Fintype Ω] [Nonempty Ω]
  (s : MatrixWork.Source G B Ω)

omit [DecidableEq X] in
theorem jobs_lower : 4^(t+1) ≤ s.count := by
  have prim := (Fact.out : (t+1).Prime).two_le
  rw [s.size,jobs_standard,show Fintype.card Port = 2^13 from Fintype.card_fin _]
  have pos : 0 < Fintype.card E *
      (t+1)^(Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1)) * Fintype.card Ω :=
    Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by omega))) Fintype.card_pos
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ pos)
  rw [show 4 = 2^2 by decide, ← pow_add, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable [Fintype X] [Fintype S] [Nonempty S]

theorem sound_real {p d : ℕ}
    (small : G.Sound (1 / ((t+1:ℕ):ℝ)^2)) (si : Spectral s.inner)
    (so : ∀ y, Spectral (s.outer y))
    (_big : 512 ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (s.paths.path e) p d s.paths.size (t+1))
    (r : ℕ → ℕ → ℝ) (C : ℝ)
    (run : RealTimes.Rectangular s.route.matrix r s.choices.count s.count C) :
    (cutNumerator p (t+1) (volume s.choices.count s.count (t+1)) : ℝ) <
      (cutDenominator d : ℝ) * C := by
  have nj := lt_of_lt_of_le (by decide : 0 < 2) s.route.hn
  have nm := nj.trans_le s.route.n_le
  have hc : 0 ≤ C := (add_nonneg (run.nonneg _ _ nm nj) (Nat.cast_nonneg _)).trans
    (run.cap _ _ nm nj)
  by_cases many : 2^18 ≤ t+1
  · have raw := direct_sound G B s.lineId s.choices s.spectrum s.paths.path
      s.system.linearTest small s.system.onto s.inner s.outer
      (mix13 _ (Fintype.card_fin _) si)
      (fun y => by
        letI : Nonempty (Tests.Incoming G y) := populated G y
        exact mix13 _ (Fintype.card_fin _) (so y))
      s.represents many s.paths.pos hp ratio bound s.paths.inc (RealTimes.integral run)
    have cast : (cutNumerator p (t+1) (volume s.choices.count s.count (t+1)) : ℝ) <
        (cutDenominator d : ℝ)*⌊C⌋₊ := by
      unfold cutNumerator cutDenominator windows
      exact_mod_cast raw
    exact cast.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _))
  · have hz : windows (t+1) = 0 := Nat.div_eq_of_lt (lt_of_not_ge many)
    have pos : 0 < C := (add_pos_of_nonneg_of_pos (run.nonneg _ _ nm nj)
      (Nat.cast_pos.mpr ((s.route.restricted 0 nm).2 0).1)).trans_le (run.cap _ _ nm nj)
    have hd := hp.trans_le ratio
    simp only [cutNumerator,cutDenominator,hz,mul_zero,zero_mul,Nat.cast_zero]
    positivity

#print axioms sound_real
end FinalT2
