import CheckWorkLink
import CheckWorkComplete
import CheckWorkSafety

namespace SharpFlow.Advice.Eliminate.CheckWork
set_option exponentiation.threshold 3000
set_option maxRecDepth 3000
set_option maxHeartbeats 300000

/-- Padded elementary operations for generating a dimension and writing
its length in unary. Dim.work also bounds the dimension itself. -/
def lengthTime (d : Dim) (i : ℕ) := 32 * (d.work i + i + 3)^3

theorem length_small (d : Dim) : Small (lengthTime d) := by
  have h : Small fun i => d.work i + i + 3 :=
    ((d.work_small.add Small.par).add (Small.const 1)).mono (fun i => by omega)
  exact (Small.const _).mul (h.pow 3)

def budget (i : ℕ) := lengthTime dX i + lengthTime dY i +
  bill verifier i (numX i + numY i)

theorem budget_small : Small budget := by
  have hx : Small numX := ⟨2641,fun i => (lengths i).1⟩
  have hy : Small numY := ⟨1823,fun i => (lengths i).2⟩
  exact ((length_small dX).add (length_small dY)).add (bound verifier (hx.add hy))

theorem uniform :
    ∃ c : ℕ, ∀ i : ℕ,
      dX.val i = numX i ∧ dY.val i = numY i ∧
      numX i ≤ (i+2)^2641 ∧ numY i ≤ (i+2)^1823 ∧
      ∀ x w : Bits, x.length = numX i → w.length = numY i →
        run i x w = check i x w ∧
        Code.Inside i x w (verifier.width i 0) verifier [] ∧
        lengthTime dX i + lengthTime dY i + time verifier i x w ≤ (i+2)^c := by
  obtain ⟨c,h⟩ := budget_small
  refine ⟨c,fun i => ⟨dimX i,dimY i,(lengths i).1,(lengths i).2,?_⟩⟩
  intro x w hx hw
  refine ⟨run_eq i x w,verifier.all_inside _ _ _,?_⟩
  have t := time_le verifier i x w
  rw [hx,hw] at t
  exact (Nat.add_le_add_left t _).trans (h i)

theorem good_iff (i : ℕ) (x : Bits) :
    (¬ ∃ w : Bits, w.length = numY i ∧ run i x w = true) ↔
      ∃ f : Letters i, Stores x f ∧ (S i).goodTable (oldX i f) := by
  simp only [run_eq]
  exact check_complete i x

theorem old_iff (i : ℕ) (x : Bits) :
    (¬ ∃ w : Bits, w.length = numY i ∧ run i x w = true) ↔
      ∃ f : Letters i, Stores x f ∧
        ¬ ∃ w : Bits, w.length = (S i).proofBits ∧ (S i).check (oldX i f) w = true := by
  simp only [run_eq]
  exact transfer_old i x

theorem available (i : ℕ) :
    ∃ x : Bits, x.length = numX i ∧ ¬ ∃ w : Bits, w.length = numY i ∧ run i x w = true := by
  simp only [run_eq]
  exact exists_good i

/-- A plug-in theorem for the circuit produced by a uniform simulator.
Only its evaluation on inputs of the two prescribed lengths is used. -/
theorem circuit (i : ℕ) (V : Net Port)
    (sim : ∀ x w : Bits, x.length = numX i → w.length = numY i →
       V.run (read x w) = run i x w) (x : Bits) (hx : x.length = numX i) :
    (¬ ∃ w : Bits, w.length = numY i ∧ V.run (read x w) = true) ↔ valid i x := by
  apply not_congr
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  rw [sim x w hx hw,run_eq]

#print axioms uniform
#print axioms old_iff
#print axioms available
#print axioms circuit

end SharpFlow.Advice.Eliminate.CheckWork
