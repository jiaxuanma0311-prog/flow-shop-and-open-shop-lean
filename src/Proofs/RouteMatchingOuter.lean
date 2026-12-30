import RouteMatchingBudget
namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000

open SharpFlow.Advice SharpFlow.Advice.Eliminate FlowShop.Game FlowShop.Game.Projection
open scoped Classical

theorem pair_bound (H : Provider) {Y : Type} [Fintype Y] (inner N : ℕ) (outer : Y → ℕ)
    (hi : inner ≤ N) (ho : ∑ y, outer y ≤ N) :
    price H (2^13) inner + ∑ y, price H (2^13) (outer y) ≤ 2*budget H (2^13) N := by
  rw [two_mul]
  exact Nat.add_le_add ((scaled H fixedOk.1 fixedOk.2 hi).trans (Nat.mul_le_mul_right _ hi))
    (family H univ outer fixedOk.1 fixedOk.2 ho)

section
variable {E X Y H S I J T Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J]
  [DecidableEq J] [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype Y]
  [Fintype Ω] [Fintype T] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)

theorem inner_size :
    Fintype.card (T × Ω) ≤ Fintype.card (Job G B T Ω Z U) := by
  rw [Fintype.card_prod,jobs_count]
  have a : 0 < Fintype.card E := Fintype.card_pos
  have b : 0 < Fintype.card Z := Fintype.card_pos
  have c : 0 < Fintype.card U := Fintype.card_pos
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))

omit [Nonempty Z] [Nonempty E] in
theorem outer_size :
    ∑ y, Fintype.card (Base G B y × SharpFlow.Paths (T × Ω) Z t) ≤
      Fintype.card (Job G B T Ω Z U) := by
  unfold Job
  rw [Fintype.card_sigma]
  apply sum_le_sum
  intro y _
  rw [Fintype.card_prod (FlowShop.Game.Seed _ _) _]
  rw [Fintype.card_prod (Base G B y × SharpFlow.Paths (T × Ω) Z t) (Fin t → U)]
  exact (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans
    (Nat.le_mul_of_pos_left _ Fintype.card_pos)

noncomputable def walksCost (H : Provider) (T Ω Z : Type) [Fintype T] [Fintype Ω] [Fintype Z] :=
  price H (2^13) (Fintype.card (T × Ω)) +
    ∑ y, price H (2^13) (Fintype.card (Base G B y × SharpFlow.Paths (T × Ω) Z t))

theorem io_fee (Q : Provider) :
    walksCost G B Q T Ω Z ≤ 2*budget Q (2^13) (Fintype.card (Job G B T Ω Z U)) :=
  pair_bound Q _ _ (fun y => Fintype.card (Base G B y × SharpFlow.Paths (T × Ω) Z t))
    (inner_size (T:=T) (Ω:=Ω) (Z:=Z) (U:=U) G B)
    (outer_size (T:=T) (Ω:=Ω) (Z:=Z) (U:=U) G B)

theorem walks_fee (Q : Provider) {q r : ℕ}
    (jobs : Fintype.card (Job G B T Ω Z U) ≤ 2^(r*(t+1)))
    (prime : t+1 = Prime.row q +2) :
    walksCost G B Q T Ω Z ≤ (q+2)^(1+power Q (4*r+13)) := by
  have first := io_fee (T:=T) (Ω:=Ω) (Z:=Z) (U:=U) G B Q
  have bound := fixed_price Q prime jobs
  have join := Nat.mul_le_mul (show 2 ≤ q+2 by omega) bound
  rw [pow_add (q+2) 1,pow_one]
  exact first.trans join

end

section
variable {F : Formula} {x v : Bits} {k t b h z : ℕ} [Fact (t+1).Prime]
  (H : Provider) (g : Compact F x v k t b h z) (p : g.M.game.Ports g.D)
  (legal : ∀ y, ∃ a, g.M.game.valid y a)
  (Ω : Type) [Fintype Ω] [LinearOrder g.Tape] [DecidableEq g.Readout]
  [DecidableEq (Fin (4*z) → g.M.Y)]

/- Use the enumerations actually used by the matrix, so repeated
    vertices on either walk always refer to the same table entry. -/
omit [DecidableEq g.Readout] in
theorem walks
    (base : Rank (g.First p legal × Ω))
    (letters : ∀ y, Rank (g.Letter p legal y Ω WalkPort)) :
    Spectral (walk H base (2^13)) ∧
    ∀ y, Spectral (walk H (letters y) (2^13)) :=
  ⟨fixed H base,fun y => fixed H (letters y)⟩



end
end SharpFlow.Tests.Ports.Numbered

