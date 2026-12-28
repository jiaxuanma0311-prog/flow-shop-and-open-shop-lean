import GapGameTrackMachine

namespace SharpFlow.Advice.Eliminate.Closing.Track
noncomputable section
variable {K : Type} [Fintype K]

theorem delay_even (a : Init) (d : ℕ) : delay a (2*d) = a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ, delay, delay, ih]
    cases a <;> simp [flip]

namespace Rule
variable (R : Rule K) (q n : ℕ) (x : Bits)

/-- In one logical round all positions update simultaneously. The
visible registers keep the correct value at every intermediate tick. -/
theorem simulate (s r : ℕ) (hr : r < period K) (i : ℕ) (k : Rail K) :
    R.signal q n x (period K*s+r) i (R.root k) =
      wire (R.state q n x s i) k := by
  induction s generalizing i k with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add,root,R.fill q n x i k _ _ _ r hr]
    change (delay (R.boot k) (2*((sources K).length+1))).value q n i x = _
    rw [delay_even,R.boot_eq]
  | succ s ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, root]
    have e := R.propagate q n x i k (height K) (by unfold period;omega)
      (R.top k) (period K*s+r)
    apply e.trans
    let v : Move × K → Bool := fun z => R.state q n x s (z.1.index i) z.2
    have prev : R.previous q n x (period K*s+r) i = voltage v := by
      funext a
      unfold previous
      rw [ih]
      rfl
    rw [prev]
    exact R.top_eval k v

theorem tick (t i : ℕ) (k : K) :
    R.compile.stage q n x t i (num K (R.root (some k,true))) =
      R.state q n x (t/period K) i k := by
  have h := R.simulate q n x (t/period K) (t%period K)
    (Nat.mod_lt _ (show 0 < period K by unfold period;omega)) i (some k,true)
  rw [Nat.div_add_mod] at h
  exact h

/-- The outputs have stabilized on both full tracks, with zero padding
above the last significant bit. No constraint is imposed on scratch bits. -/
def Stable (T : ℕ) (p : ℕ × ℕ) :=
  p.1 < 2^T ∧ p.2 < 2^T ∧
    ∀ s ≥ T, ∀ i, R.state q n x s i R.leftOut = p.1.testBit i ∧
      R.state q n x s i R.rightOut = p.2.testBit i

theorem simulate_output {T t : ℕ} {p : ℕ × ℕ} (h : R.Stable q n x T p)
    (time : period K * T ≤ t) :
    R.compile.outputs q n t x p := by
  have pos : 0 < period K := by unfold period; omega
  have steps : T ≤ t / period K := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have ht := steps.trans (Nat.div_le_self _ _)
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  refine ⟨h.1.trans_le hi,h.2.1.trans_le hi,fun i _ => ?_,fun i _ => ?_⟩
  · exact (R.tick q n x t i R.leftOut).trans (h.2.2 _ steps i).1
  · exact (R.tick q n x t i R.rightOut).trans (h.2.2 _ steps i).2

def exponent (K : Type) [Fintype K] (c : ℕ) := period K + c

theorem clock (q c : ℕ) : period K * (q+2)^c ≤ (q+2)^exponent K c := by
  unfold exponent
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n:=period K)).le.trans
    (Nat.pow_le_pow_left (by omega) _))

theorem padded {c : ℕ} {p : ℕ × ℕ} (h : R.Stable q n x ((q+2)^c) p) :
    R.compile.outputs q n ((q+2)^exponent K c) x p :=
  R.simulate_output q n x h (clock _ _)

theorem compare {c : ℕ} {p : ℕ × ℕ} (h : R.Stable q n x ((q+2)^c) p) :
    (R.compile.circuit q n ((q+2)^exponent K c)).run (read [] x) = decide (p.1 ≤ p.2) :=
  R.compile.correct (Nat.pow_pos (by omega)) (R.padded q n x h)

#print axioms simulate
#print axioms compare
end Rule
end
end SharpFlow.Advice.Eliminate.Closing.Track
