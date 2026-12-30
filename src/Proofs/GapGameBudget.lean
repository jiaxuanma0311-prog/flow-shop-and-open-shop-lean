import GapGameCells

namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section

structure SmallCheck {M : Bundle} {u b h : ℕ} (r : M.Input u b h) where
  I : Type
  C : Type
  [fi : Fintype I]
  [fc : Fintype C]
  localCheck : Check r I C
  tape : Fintype.card I ≤ (u^8)^b
  symbol : Fintype.card C ≤ (u^8)^b
attribute [instance] SmallCheck.fi SmallCheck.fc

namespace SmallCheck
variable {M : Bundle} {u b h : ℕ} {r : M.Input u b h} (B : SmallCheck r) (hu : 16 ≤ u)

include hu in
theorem field (r : M.Input u b h) : r.q ≤ u^9 := by
  calc
    _ ≤ 2 * u^8 := r.limit.le
    _ ≤ u * u^8 := Nat.mul_le_mul_right _ (by omega)
    _ = u^9 := (pow_succ' _ _).symm

include hu in
theorem cells : Fintype.card (Check.Cell r B.I) ≤ u^(8*b+32) := by
  have hu' : 0 < u := by omega
  have card : Fintype.card (ZMod r.q) ≤ u^9 := by rw [ZMod.card]; exact field hu r
  have size : r.d+2 ≤ u^4 := by have := r.ds; omega
  have block : Fintype.card r.J * (Fintype.card (ZMod r.q) *
      ((r.d+1) * (Fintype.card (ZMod r.q) * Fintype.card (ZMod r.q)))) ≤ u^(8*b+31) := by
    refine le_trans (Nat.mul_le_mul r.queries (Nat.mul_le_mul card
      (Nat.mul_le_mul (by omega : r.d+1 ≤ u^4) (Nat.mul_le_mul card card)))) ?_
    rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
  have state : Fintype.card r.J * (Fintype.card (ZMod r.q) *
      ((r.d+2) * Fintype.card (ZMod r.q))) ≤ u^(8*b+31) := by
    refine le_trans (Nat.mul_le_mul r.queries (Nat.mul_le_mul card
      (Nat.mul_le_mul size card))) ?_
    rw [←pow_mul,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right hu' (by omega)
  have old : Fintype.card B.I ≤ u^(8*b+31) := by
    refine B.tape.trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right hu' (by omega)
  unfold Check.Cell
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have one : 1 ≤ u^(8*b+31) := Nat.pow_pos hu'
  refine le_trans (Nat.add_le_add (Nat.add_le_add old (Nat.add_le_add state block)) one) ?_
  rw [show 8*b+32 = 8*b+31+1 by omega,pow_succ u (8*b+31)]
  exact (show _ = u^(8*b+31)*4 by omega).le.trans (Nat.mul_le_mul_left _ (by omega))

include hu in
theorem all_cells :
    Fintype.card (Rows.Tape u (Check.Cell r B.I) B.C) ≤ u^(8*b+225) := by
  have hu' : 0 < u := by omega
  unfold Rows.Tape Net.Bank.Tape
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have blocks : (u^8)^24 * Fintype.card (Check.Cell r B.I) ≤ u^(8*b+224) := by
    refine le_trans (Nat.mul_le_mul_left _ (B.cells hu)) ?_
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right hu' (by omega)
  have sym : Fintype.card B.C ≤ u^(8*b+224) := by
    refine B.symbol.trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right hu' (by omega)
  have one : 1 ≤ u^(8*b+224) := Nat.pow_pos hu'
  refine le_trans (Nat.add_le_add (Nat.add_le_add sym blocks) one) ?_
  rw [show 8*b+225 = 8*b+224+1 by omega,pow_succ u (8*b+224)]
  exact (show _ = u^(8*b+224)*3 by omega).le.trans (Nat.mul_le_mul_left _ (by omega))

theorem ready (hb : 10 ≤ b) (hl : M.game.LocalSizes (u^8) b)
    (B : SmallCheck r) : HasNet b (r.next hu) u := by
  refine ⟨{ I := Rows.Tape u (Check.Cell r B.I) B.C, J := ZMod r.q,
            net := (B.localCheck.row hu).presentation (addresses hl).some,
            tape := (B.all_cells hu).trans ?_, index := ?_ }⟩
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [ZMod.card]
    exact (field hu r).trans (Nat.pow_le_pow_right (by omega) (by omega))
end SmallCheck

def SingleChecks (b h : ℕ) := ∀ (M : Bundle) (u : ℕ), 16 ≤ u →
  HasNet b M (u^8) → M.game.LocalSizes (u^8) b →
  ∃ r : M.Input u b h, Nonempty (SmallCheck r)

theorem steps {b h : ℕ} (hb : 10 ≤ b) (checker : SingleChecks b h) :
    LocalConstruction (HasNet b) b h := by
  intro M u hu ready hl
  obtain ⟨r,⟨B⟩⟩ := checker M u hu ready hl
  exact ⟨r,SmallCheck.ready hu hb hl B⟩

#print axioms steps
end
end FlowShop.Game.Projection.Bundle
