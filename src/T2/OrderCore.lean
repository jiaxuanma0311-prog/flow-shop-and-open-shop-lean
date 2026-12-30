import SharpLift
import RealTimes
import Mathlib.Data.Finset.Lattice.Fold
namespace FinalT2.Order
open SharpFlow FlowShop Finset

variable {m n i j k r U : ℕ} {p ρ : Grid}

/-- The ranks may have gaps. Only the relative order on each row matters. -/
def StrictRows (m n : ℕ) (ρ : Grid) : Prop :=
  ∀ i j k, i < m → j < n → k < n → ρ i j = ρ i k → j = k

def Respects (m n : ℕ) (p ρ : Grid) (s : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j k, i < m → j < n → k < n → ρ i j < ρ i k → s i j + p i j ≤ s i k

def step (n : ℕ) (p ρ t : Grid) : Grid := fun i j =>
  max (if i = 0 then 0 else t (i-1) j + p (i-1) j)
    ((range n).sup (fun l => if ρ i l < ρ i j then t i l + p i l else 0))

def steps (n : ℕ) (p ρ : Grid) : ℕ → Grid
  | 0 => fun _ _ => 0
  | r+1 => step n p ρ (steps n p ρ r)

def earliest (m n : ℕ) (p ρ : Grid) := steps n p ρ (m*n)

theorem steps_bound (bounded : ∀ i j, i < m → j < n → p i j ≤ U)
    (ρ : Grid) (r : ℕ) (i j : ℕ) (hi : i < m) (hj : j < n) :
    steps n p ρ r i j ≤ r*U := by
  induction r generalizing i j with
  | zero => simp [steps]
  | succ r ih =>
    rw [steps,step,Nat.succ_mul]
    apply max_le
    · split
      · exact Nat.zero_le _
      exact Nat.add_le_add (ih _ _ (by omega) hj) (bounded _ _ (by omega) hj)
    · apply Finset.sup_le
      intro l hl
      have hn := mem_range.mp hl
      split
      · exact Nat.add_le_add (ih _ _ hi hn) (bounded _ _ hi hn)
      exact Nat.zero_le _

theorem earliest_bound (bounded : ∀ i j, i < m → j < n → p i j ≤ U)
    (ρ : Grid) (i j : ℕ) (hi : i < m) (hj : j < n) :
    earliest m n p ρ i j ≤ m*n*U := steps_bound bounded ρ _ i j hi hj

#print axioms steps_bound

end FinalT2.Order

