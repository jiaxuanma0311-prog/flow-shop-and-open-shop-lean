import EliminateCounts
namespace SharpFlow.Advice.Eliminate.Sampling.Build
open scoped Classical
noncomputable section
variable {R : Type} {p q : Set (R → Bool)} {n m : ℕ}

open FlowShop.CurrentPaths.Seed.Existence
namespace Instance
/-- Explicit bit budget, deliberately larger than the bit length
of either product. Only cardinals, never the row count to a power,
appear in the bit budget. -/
def width (a W P j : ℕ) := a*W + P*110 + 1 + j + 1

theorem powWidth (a w : ℕ) : a^w ≤ 2^(a*w) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (Nat.lt_two_pow_self).le

theorem fits (a W P j : ℕ) :
    let l := width a W P j
    P^110 < 2^l ∧ j < 2^l ∧ a^W*P^110 < 2^l ∧
    (a^W*P^110+a^W)*j < 2^l ∧ j*(a^W*P^110) < 2^l := by
  let t := a*W+P*110
  have h : a^W*P^110 ≤ 2^t := by
    rw [show t = _+_ from rfl,pow_add]
    exact Nat.mul_le_mul (powWidth a W) (powWidth P 110)
  have u : a^W ≤ 2^t := (powWidth _ _).trans (Nat.pow_le_pow_right (by decide) (by unfold t;omega))
  have v : a^W*P^110 + a^W ≤ 2^(t+1) := by rw [pow_succ 2 t];omega
  have hj : j ≤ 2^j := (Nat.lt_two_pow_self).le
  have s := Nat.mul_le_mul v hj
  rw [←pow_add] at s
  have x : (a^W*P^110+a^W)*j < 2^(width a W P j) :=
    lt_of_le_of_lt s (Nat.pow_lt_pow_right (by decide) (by unfold width t;omega))
  refine ⟨lt_of_le_of_lt (powWidth P 110) ?_,lt_of_le_of_lt hj ?_,
    lt_of_le_of_lt h ?_,x,?_⟩
  · exact Nat.pow_lt_pow_right (by decide) (by unfold width;omega)
  · exact Nat.pow_lt_pow_right (by decide) (by unfold width;omega)
  · exact Nat.pow_lt_pow_right (by decide) (by unfold width t;omega)
  · rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) x

def scaleCost (l z : ℕ) := mulCost l (addCost l (mulCost l z l)) l
def compareCost (l z u : ℕ) := l*(4*(scaleCost l z + mulCost l u l)+12)
def charge (a b W P j k : ℕ) :=
  let l := width a W P j
  let z := rowCost l k a b W
  compareCost l z (sumCost l z j)

theorem finalCompare {a W P j z u : ℕ} {x y : R → ℕ}
    (hp : Fixed p)
    (hx : Word p (width a W P j) z x) (hy : Word p (width a W P j) u y)
    (sx : ∀ r, x r ≤ a^W) (sy : ∀ r, y r ≤ j) :
    Can p (compareCost (width a W P j) z u)
      (fun r => decide ((x r * P^110 + a^W)*j < y r * (a^W * P^110))) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := fits a W P j
  have left := mulConst hp (add hp (mulConst hp hx h₁)
    ((constWord hp (a^W)).up (Nat.zero_le _))) h₂
  have right := mulConst hp hy h₃
  exact ltCost hp (left.up (Nat.le_add_right _ (mulCost (width a W P j) u (width a W P j))))
    (right.up (Nat.le_add_left _ _))
    (fun r => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (sx r)) _)) h₄)
    (fun r => lt_of_le_of_lt (Nat.mul_le_mul_right _ (sy r)) h₅)

variable {A J Q : Type} [Fintype A] [Fintype Q] [Fintype J]
variable (I : Instance R A J Q) {k W : ℕ}

def decision (W P : ℕ) (r : R) :=
  let base := Fintype.card A ^ W
  decide ((ways (I.program r) W (I.start r) * P^110 + base)*Fintype.card J <
    hits (I.row r) (I.program r) W (I.start r) * (base * P^110))

theorem compute (h : I.Wired p k W) (P : ℕ) :
    Can p (charge (Fintype.card A) (Fintype.card Q) W P (Fintype.card J) k)
      (I.decision W P) := by
  let l := width (Fintype.card A) W P (Fintype.card J)
  exact finalCompare (a:=Fintype.card A) (j:=Fintype.card J) (P:=P) (W:=W)
    h.fixed (I.readout h none l) (I.total h l)
    (fun r => (ways_correct (I.program r) W (I.start r)).2)
    (fun r => (hits_correct (I.row r) (I.program r) W (I.start r)).2)

end Instance

end
end SharpFlow.Advice.Eliminate.Sampling.Build
