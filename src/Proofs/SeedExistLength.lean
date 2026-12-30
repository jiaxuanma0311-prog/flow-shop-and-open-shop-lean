import SeedExistSize
import SeedExistDepth

namespace FlowShop.CurrentPaths.Seed.Existence
noncomputable section

/-- One value of k, one prefix, one suffix, and a row index for each
    possible block start on a branch. The common child seed is reused. -/
def branchBits (P C b : ℕ) :=
  P.log2 + 2*(C*P) + (C*P/P.log2 + 1) * rowBits P b

theorem branch_linear (P C b : ℕ) (hp : 2 ≤ P) :
    branchBits P C b ≤ (1 + 2*C + 2*(C+1)*(b+1000))*P := by
  have h1 := Nat.log2_le_self P
  have h2 : 1 ≤ P.log2 := by
    apply le_of_not_gt
    intro bad
    have e := (Nat.log2_lt (by omega : P ≠ 0)).mp bad
    norm_num at e
    omega
  have hu : Fintype.card Unit ≤ P^b := by
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by omega)
  have hb := (advice_size hp hu (by omega : 1 < 2*P)).1
  have w : (C*P/P.log2 + 1)*P.log2 ≤ C*P + P.log2 := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self (C*P) P.log2) _
  have g : (C*P/P.log2 + 1)*(P.log2+1) ≤ 2*((C+1)*P) := calc
    _ ≤ (C*P/P.log2 + 1)*(2*P.log2) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((C*P/P.log2+1)*P.log2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [Nat.add_mul C 1,one_mul]; omega)
  have bnd : (C*P/P.log2 + 1) * rowBits P b ≤ 2*((C+1)*P)*(b+1000) := by
    refine le_trans (Nat.mul_le_mul_left _ hb) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ g
  unfold branchBits
  calc
    _ ≤ P + 2*(C*P) + 2*((C+1)*P)*(b+1000) :=
      Nat.add_le_add (Nat.add_le_add_right h1 _) bnd
    _ = _ := by ring

theorem width_lt (P : ℕ) (hp : 2 ≤ P) : 2^(P.log2+1)-1 < 2*P := by
  have le := Nat.log2_self_le (n:=P) (by omega)
  rw [pow_succ]
  omega

#print axioms branch_linear
end
end FlowShop.CurrentPaths.Seed.Existence
