import SeedExistTail

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A Q : Type} [Fintype A] {P b W : ℕ}

set_option exponentiation.threshold 1500 in
/-- The advice shape uses a logarithmic row index. The table itself and
    the explicit branching program have polynomially many cells. -/
theorem advice_size (p : 2 ≤ P) (aw : Fintype.card A ≤ P^b) (ww : W < 2*P) :
    rowBits P b ≤ (P.log2+1)*(b+1000) ∧
    Fintype.card (Rows P b)*W ≤ 4*P^(b+1001) ∧
    W*P^500*Fintype.card A ≤ 2*P^(b+501) := by
  have bound : 2 ≤ P^(b+1000) := p.trans (Nat.le_self_pow (by omega) _)
  have l := Nat.log2_self_le (n:=P^(b+1000)-1) (by omega)
  have e : 2^(P^(b+1000)-1).log2 < 2^((P.log2+1)*(b+1000)) := by
    rw [pow_mul 2]
    have h := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=P)).le (b+1000)
    exact lt_of_lt_of_le (by omega) h
  refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e,?_,?_⟩
  · exact (Nat.mul_le_mul (rows_card p b).2.le ww.le).trans (le_of_eq (by ring))
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ ww.le) aw).trans (le_of_eq (by ring))

theorem counter_size (aw : Fintype.card A ≤ P^b)
    (q : Program A Q) (x : Q) (n : ℕ) :
    ways q n x < 2^((P.log2+1)*(b*n)+1) := by
  have cap := (ways_correct q n x).2.trans (Nat.pow_le_pow_left aw _)
  rw [← pow_mul] at cap
  refine lt_of_le_of_lt cap ?_
  have hp := Nat.lt_log2_self (n:=P)
  have h := Nat.pow_le_pow_left hp.le (b*n)
  rw [← pow_mul] at h
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

#print axioms advice_size
#print axioms counter_size

end Existence
end
end FlowShop.CurrentPaths.Seed
