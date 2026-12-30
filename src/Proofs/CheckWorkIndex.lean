import JointInstance

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint.Forest Seed.Existence Sampling
set_option exponentiation.threshold 3000

abbrev S (i : ℕ) := shapeFor i (by decide : 2 ≤ 26)
def R (i : ℕ) := 2 ^ (((i+2)^1819 - 1).log2 + 1)
def A (i : ℕ) := 2^26 * (2^13)^(((i+2)^60 - 1).log2 + 1)
def W (i : ℕ) := 2^((i+2).log2 + 1) - 1
def Q (i : ℕ) := (i+2)^500

/-- Least significant digit first, for the seed bits and the successive ports. -/
def rowIndex (i : ℕ) : Rows (i+2) 819 ≃ Fin (R i) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

def lastIndex : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

def coinIndex : Toss 26 ≃ Fin (2^26) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) lastIndex).trans
    finSumFinEquiv)).trans finSumFinEquiv

def letterIndex (i : ℕ) : (Toss 26 × PortString (i+2)) ≃ Fin (A i) :=
  (Equiv.prodCongr coinIndex finFunctionFinEquiv).trans finProdFinEquiv

def pair {m n : ℕ} (x : Fin m) (y : Fin n) : Fin (m*n) := finProdFinEquiv (x,y)

theorem pair_val {m n : ℕ} (x : Fin m) (y : Fin n) :
    (pair x y).val = y.val + n*x.val := rfl

def numX (i : ℕ) := R i * W i * A i
def numT (i : ℕ) := W i * Q i * A i
def numY (i : ℕ) := (numT i + 1) * Q i + Q i

theorem cardR (i : ℕ) : Fintype.card (Rows (i+2) 819) = R i :=
  (Fintype.card_congr (rowIndex i)).trans (Fintype.card_fin _)
theorem cardA (i : ℕ) : Fintype.card (S i).A = A i :=
  (Fintype.card_congr (letterIndex i)).trans (Fintype.card_fin _)

theorem numX_eq (i : ℕ) : numX i = (S i).bits := by
  rw [numX,Sampling.Shape.bits,Fintype.card_prod,Fintype.card_fin,cardA,←cardR]
  rfl

theorem numY_le (i : ℕ) : numY i ≤ (S i).proofBits := by
  simp only [Shape.proofBits,Shape.Field,Shape.State,Fintype.card_sum,Fintype.card_option,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,cardA]
  rw [numY,show (numT i+1)*Q i + Q i = Q i + Q i + numT i * Q i by ring]
  change Q i + Q i + (W i * Q i * A i) * Q i ≤
    (Q i + 1 + W i * (Q i * A i)) * (Q i * 2)
  rw [←Nat.mul_assoc (W i),Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem lengths (i : ℕ) :
    numX i ≤ (i+2)^2641 ∧ numY i ≤ (i+2)^1823 :=
  ⟨(numX_eq i).le.trans (S i).lengths.1, (numY_le i).trans (S i).lengths.2⟩

end SharpFlow.Advice.Eliminate.CheckWork

