import GapGameTrackHalt
import GapGameClosingMain
import RouteCharge

namespace SharpFlow.Advice.Eliminate.Closing.Track
open Traversal
noncomputable section
set_option maxHeartbeats 800000
variable {a h z L d c : ℕ} {B H : ℝ} {C : Context a h z B H}

/-- Account for all bits already on the input tape, including the
admissible advice word, before allowing for the simulated running time. -/
def span (c : ℕ) := max (4*(2*alphabet+1003)) c + 2

set_option exponentiation.threshold 3000 in
theorem span_bound (r : Request) {t : ℕ} (ht : t ≤ (r.q+2)^c) :
    r.bits.length+t+1 ≤ (r.q+2)^span c := by
  let q := r.q
  let b := 2*alphabet+1003
  let f := max (4*b) c
  have up : Prime.row q+2 ≤ (q+2)^4 :=
    (Nat.lt_two_pow_self (n:=Prime.row q+2)).le.trans (Prime.radix_bound q)
  have bit : (chosenShape q).bits ≤ (q+2)^f := calc
    _ ≤ (Prime.row q+2)^b := (chosenShape q).lengths.1
    _ ≤ ((q+2)^4)^b := Nat.pow_le_pow_left up _
    _ ≤ (q+2)^f := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have step : t ≤ (q+2)^f := ht.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have unit : q+2 ≤ (q+2)^f := by
    have ge : 1 ≤ f := (show 1 ≤ 4*b from by unfold b;omega).trans (le_max_left _ _)
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q+2) ge
  rw [r.length]
  change q+(chosenShape q).bits+t+1 ≤ (q+2)^(f+2)
  rw [pow_add]
  have four := Nat.mul_le_mul_left ((q+2)^f) (show 4 ≤ (q+2)^2 by nlinarith)
  omega

namespace Tape
variable {Q : Type} [Fintype Q] (T : Tape Q)
    (choose : ∀ r, Recipe C L r) (A : Algorithm)

/-- The finite local program only needs to reach a fixed configuration
and write the two integers, on the finite part that it can visit. -/
def Computes (d c : ℕ) :=
  T.Quiet ∧ ∀ r : Request, ∃ t ≤ (r.q+2)^c,
    T.Halts r.q r.bits t (Call.operands d A (choose r).call)

theorem executes (run : T.Computes choose A d c) :
    Executes choose d T.bits.compile (degree Q (span c)) A := by
  intro r
  obtain ⟨t,bound,halt⟩ := run.2 r
  have split : r.q ≤ r.bits.length := by rw [r.length]; omega
  exact T.padded (T.stable_of_halt run.1 split halt (span_bound r bound))

theorem result {j : Scale} (lower : Lower C d)
    (quality : Guarantees A j L 1 (factor h z d)) (run : T.Computes choose A d c) :
    T.bits.compile.Result (degree Q (span c)) :=
  (((lower.2.2.2 L choose).2 A j quality).2 _ _ (T.executes choose A run))

#print axioms executes
#print axioms result
end Tape
end
end SharpFlow.Advice.Eliminate.Closing.Track
