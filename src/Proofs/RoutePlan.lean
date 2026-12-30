import RouteCompactAnswer
import RouteCharge
import JointUniform

namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection Traversal
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2500000

/-- Certificate of which test was used and of the cost of its
    matrix-construction stage. The two branches making no matrix have
    zero *matrix* cost. No preselected complement is used. -/
inductive MatrixPlan (cutoff L a h z d : ℕ) (F : Formula) (x v : Bits) (k : ℕ) :
    (Algorithm → Bool) → ℕ → Prop where
  | small (short : (F.input x v k).length ≤ cutoff) :
      MatrixPlan cutoff L a h z d F x v k
        (fun _ => (allBits k).any (fun w => F.sat x (v++w))) 0
  | illegal {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t a h z)
      (bad : ¬ ∀ y, ∃ l, g.M.game.valid y l) :
      MatrixPlan cutoff L a h z d F x v k (fun _ => false) 0
  | matrix {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t a h z)
      (prime : t+1 = Prime.row (F.input x v k).length+2)
      (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
      {X : Type} [Fintype X] [Nonempty X] [LinearOrder g.Tape] [DecidableEq g.Readout]
      [DecidableEq (Fin (4*z) → g.M.Y)]
      (inner : g.First p legal × X → WalkPort → g.First p legal × X)
      (outer : ∀ y, g.Letter p legal y X WalkPort → WalkPort → g.Letter p legal y X WalkPort)
      (si : Tests.Spectral inner) (so : ∀ y, Tests.Spectral (outer y))
      (large : 512 ≤ t+1) (threshold : L ≤ t+1)
      {J : ℕ} (R : Raw (t+1) J X)
      (ki : Fintype.card R.I ≤ 2^(t+1).log2)
      (ui : Fintype.card R.U ≤ 2^(Raw.rest (t+1) depth alphabet))
      (entropy : R.Estimates 1 d) :
      MatrixPlan cutoff L a h z d F x v k (g.test p legal inner outer R.family 1 d)
        (g.charge p legal inner outer R.family)

namespace MatrixPlan
variable {cutoff L a h z d k cost : ℕ} {F : Formula} {x v : Bits} {result : Algorithm → Bool}
def degree (h z : ℕ) := 10 + 40*(Compact.exponent h z (seedFactor depth alphabet)+4)

theorem bound (r : MatrixPlan cutoff L a h z d F x v k result cost) :
    cost ≤ ((F.input x v k).length+2)^degree h z := by
  cases r with
  | small | illegal => exact Nat.zero_le _
  | matrix g prime p legal inner outer si so large threshold R ki ui entropy =>
    obtain ⟨seed⟩ := R.address ki ui
    exact g.charge_length p legal inner outer R.family (seed_size (by omega) seed)
      (Fintype.card_fin _) (Fintype.card_fin _) prime

theorem run (r : MatrixPlan cutoff L a h z d F x v k result cost)
    (hd : 6 ≤ d) {j : Scale} {A : Algorithm}
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    Execution cutoff F x v k (result A) := by
  cases r with
  | small h => exact .small h
  | illegal g bad => exact g.illegal bad
  | matrix g prime p legal inner outer si so large threshold R ki ui entropy =>
    obtain ⟨seed⟩ := R.address ki ui
    exact g.checked_query p legal inner outer R.family (seed_size (by omega) seed)
      (Fintype.card_fin _) (Fintype.card_fin _) si so large threshold (by decide)
      (by omega) (R.reading (by decide) (by omega) entropy) quality
end MatrixPlan
end
end SharpFlow.Advice.Eliminate
#print axioms SharpFlow.Advice.Eliminate.MatrixPlan.run
#print axioms SharpFlow.Advice.Eliminate.MatrixPlan.bound
