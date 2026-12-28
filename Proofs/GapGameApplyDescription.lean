import GapGameApplySize
import GapGameApplyLimits

namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
variable {T a : ℕ} {M : Bundle} {S K X : Type} [Fintype K] [Fintype X]

/-- A dense numbering of the terminals followed by one new wire per
    NAND. One record for each terminal, gate, and the output. Two
    address fields and four tag bits suffice for every record. -/
def records (V : SharpFlow.Advice.Eliminate.Net (Bool ⊕ X × K)) :=
  Fintype.card (Bool ⊕ X × K) + V.size + 1

def Described (n : ℕ) (bits : S ↪ (K → Bool)) (test : (X → S) → Prop) :=
  ∃ (V : SharpFlow.Advice.Eliminate.Net (Bool ⊕ X × K)) (W : ℕ),
    records V ≤ 2^W ∧ records V * (4 + 2*W) ≤ n ∧
    ∀ y, V.run (Sum.elim id (fun z => bits (y z.1) z.2)) = true ↔ test y

theorem addresses (ht : 16 ≤ T) (ha : 225 ≤ a) :
    T^(28*a+42) ≤ 2^(T^a) := by
  have slack : 28*a+42 ≤ T^(a-1) := by
    have aux : a-3 < T^(a-3) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by omega : 2 ≤ T) _)
    have bb : 256 ≤ T^2 := Nat.pow_le_pow_left ht 2
    rw [show a-1 = 2+(a-3) by omega,pow_add]
    exact le_trans (by omega) (Nat.mul_le_mul_right _ bb)
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=T)).le (28*a+42))
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left T slack).trans_eq
    ((pow_succ' T (a-1)).symm.trans (congrArg _ (by omega)))

theorem Tight.description (P : Tight M T a) (x : M.X) (ht : 16 ≤ T)
    (ha : 225 ≤ a) (bits : M.S × Bool ↪ (K → Bool)) (hk : Fintype.card K ≤ T^10) :
    Described (length T a) bits (P.checks x) := by
  obtain ⟨V,v,proof⟩ := P.size x bits ht ha hk
  have t := P.terminals x ht ha hk
  have n : records V ≤ T^(28*a+42) := by
    have b : 1 ≤ T^(28*a+40) := Nat.pow_pos (by omega)
    have high : 256 ≤ T^2 := Nat.pow_le_pow_left ht 2
    change Fintype.card (P.Terminal x K) + V.size + 1 ≤ _
    rw [show 28*a+42 = (28*a+40)+2 by omega,pow_add T (28*a+40)]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ high)
  have mult : 4+2*T^a ≤ T^(a+1) := by
    have pos : 1 ≤ T^a := Nat.pow_pos (by omega)
    rw [pow_succ T a]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ ht)
  refine ⟨V,T^a,n.trans (addresses ht ha),?_,?_⟩
  · refine (Nat.mul_le_mul n mult).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro y
    have eq : (Sum.elim id (fun z : P.Position x × K => bits (y z.1) z.2)) = P.load x bits y := by
      funext i
      rcases i with b|⟨z,i⟩ <;> rfl
    rw [eq,proof]
    exact decide_eq_true_iff

#print axioms Tight.description
end
end FlowShop.Game.Projection.Bundle.Apply
