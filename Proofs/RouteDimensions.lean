import RouteCompact

namespace SharpFlow.Tests
open FlowShop.Game
open scoped Classical
set_option synthInstance.maxSize 1000
variable {E X Y H S I J : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype Y]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  (Ω Z U : Type)
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]

/-- Each size parameter is bounded by the actual job count, without
    imposing further asymptotic assumptions on the local verifier. -/
theorem input_dimensions :
    let n := Fintype.card (Job G B (Start G B) Ω Z U)
    Fintype.card I ≤ n ∧ Fintype.card J ≤ n ∧
    Fintype.card (Option (Slot B.o)) ≤ n ∧ Fintype.card E ≤ n := by
  intro n
  let D := Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1)
  have base : 2 ≤ t+1 := (Fact.out : (t+1).Prime).two_le
  have le : D ≤ (t+1)^D :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left base D)
  have pos : 0 < Fintype.card E := Fintype.card_pos
  have a : (t+1)^D ≤ n := by
    unfold n
    rw [jobs_standard]
    exact le_trans (Nat.le_mul_of_pos_left _ pos)
      (le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
        (Nat.le_mul_of_pos_right _ (by positivity)))
  have e : Fintype.card E ≤ n := by
    unfold n
    rw [jobs_standard]
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
        (Nat.le_mul_of_pos_right _ (by positivity)))
  have s : Fintype.card I ≤ Fintype.card (Slot B.o) := by
    unfold Slot
    rw [Fintype.card_sum]
    omega
  rw [Fintype.card_option]
  unfold D at le a
  omega

end SharpFlow.Tests

