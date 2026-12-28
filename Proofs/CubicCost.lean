import CubicPaint
import CubicPush
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

/-- One pass writes row flags. The second pass writes contributions.
    This count includes all rejected operation-machine pairs. -/
def visitWork (s : Shop) (o : Oracle ω M) :=
  ∑ l : Round s, (8*(Fintype.card (Op s)*s.m) + (sweep (l.val+1) (clock s o l)).2)

theorem visit_cubic (s : Shop) (o : Oracle ω M) (hn : 0 < s.n) :
    visitWork s o ≤ 400*(s.n*s.m)^3 := by
  let N := s.n*s.m
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have h := (levels s).2.trans (Nat.mul_le_mul_left _ hm)
  have u := Nat.mul_le_mul (op_count s) hm
  have b (l : Round s) :
      8*(Fintype.card (Op s)*s.m) + (sweep (l.val+1) (clock s o l)).2 ≤ 20*N^2 := by
    have w := sweep_cost (l.val+1) (clock s o l)
    change Fintype.card (Op s)*s.m ≤ N*N at u
    rw [sq]
    omega
  apply le_trans (sum_le_sum (fun l _ => b l))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ h).trans_eq (by unfold N;ring)

/-- Candidate flags are cleared once and scanned once for compact
    row indices. Initialize every retained cell even in all-zero rows. -/
def expenses (s : Shop) (o : Oracle ω M) :=
  roundingWork s + dataCost s + blockCost s + clockCost s +
  (∑ l, keyWork s o l) + visitWork s o + 8*candidates s + reservedCells s o +
  (∑ l, cols s l) + frameCost (resultClock s o) +
  colorCost (resultClock s o) + writeCost (palette s o)

theorem expenses_cubic (s : Shop) (o : Oracle ω M) (hn : 0 < s.n) :
    expenses s o ≤ 1721*(s.n*s.m)^3 := by
  have hp := Nat.mul_pos hn s.pos
  have b1 : s.n*s.m ≤ (s.n*s.m)^3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right hp (by decide : 1 ≤ 3))
  have b2 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  have a := rounding_cost s hn
  have b := data_cost s hn
  have c := block_cost s hn
  have d := clock_cost s hn
  have e := key_cost s o hn
  have f := visit_cubic s o hn
  have g := candidate_rows s hn
  have i := empty_cells s o hn
  have j := sum_cols s
  have l := frame_cost (resultClock s o) hn
  have m := paint_cubic (resultClock s o) hn
  have n := write_cost (palette s o) hn
  unfold expenses
  omega

end
end FlowShop.Cubic

