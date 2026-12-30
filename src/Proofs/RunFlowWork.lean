import RunFlowWrite
import RunFlowFrame
import RunFlowBlocks

/-! An arithmetic/comparison count, allowing direct scans even for a
    dense input. The fourth-power intermediate allowance is below the
    final exponent. It avoids a sparse-pointer running-time premise. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {ω M : ℝ}

def reservedCells (s : Shop) (o : Oracle ω M) :=
  ∑ l : Round s, rowCount s o l * cols s l

def candidates (s : Shop) :=
  ∑ l : Round s, Fintype.card ((build s).Row (l.val+1))

theorem empty_cells (s : Shop) (o : Oracle ω M) (hn : 0 < s.n) :
    reservedCells s o ≤ 20*(s.n*s.m)^3 := by
  have a (l : Round s) : rowCount s o l * cols s l ≤ (s.n*s.m)^2 * cols s l :=
    Nat.mul_le_mul_right _ (row_count s hn o l)
  apply le_trans (sum_le_sum (fun l _ => a l))
  rw [← mul_sum]
  exact le_trans (Nat.mul_le_mul_left _ (sum_cols s)) (le_of_eq (by ring))

theorem candidate_rows (s : Shop) (hn : 0 < s.n) :
    candidates s ≤ 40*(s.n*s.m)^3 := by
  let N := s.n*s.m
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have h : 1 ≤ N := Nat.mul_pos hn s.pos
  have a : Fintype.card (Op s) ≤ N := op_count s
  have small (l : Round s) :
      Fintype.card ((build s).Row (l.val+1)) ≤ (build s).H * (N * (2*N)) := by
    simp only [Paths.Row,Paths.Label,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul l.isLt (Nat.mul_le_mul hm (show Fintype.card (Op s)+1 ≤ 2*N by omega))
  apply le_trans (sum_le_sum (fun l _ => small l))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←mul_assoc,←sq]
  exact le_trans (Nat.mul_le_mul_right _ ((levels s).1.trans (Nat.mul_le_mul_left _ hm)))
    (le_of_eq (by unfold N;ring))

def resultClock (s : Shop) (o : Oracle ω M) := (build s).clk (finalSigns s o) 0
def palette (s : Shop) (o : Oracle ω M) := selected (certificate s o)

/-- Counts include integer preprocessing, block and clock scans, a
    comparison sort and prefix grouping at each level, testing and
    packing the live rows, evaluating the matrix, selecting colors,
    the two prefix sums for each visit, and restoring the zeros.
    The second inspection charge covers the Boolean accumulation.
    Candidate rows and cells incur a charge even for empty sums. -/
def internal (s : Shop) (o : Oracle ω M) :=
  roundingWork s + dataCost s + blockCost s + clockCost s +
  (∑ l, keyWork s o l) + 2*checking s o + candidates s + reservedCells s o +
  (∑ l, cols s l) + matrixCost s o + frameCost (resultClock s o) +
  colorCost (resultClock s o) + writeCost (palette s o)

theorem internal_bound (s : Shop) (o : Oracle ω M) (hn : 0 < s.n) :
    internal s o ≤ 1321 * (s.n*s.m)^4 := by
  have hp := Nat.mul_pos hn s.pos
  have b1 : s.n*s.m ≤ (s.n*s.m)^4 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right hp (by decide : 1 ≤ 4))
  have b2 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)
  have b3 := Nat.pow_le_pow_right hp (by decide : 3 ≤ 4)
  have a := rounding_cost s hn
  have b := data_cost s hn
  have c := block_cost s hn
  have d := clock_cost s hn
  have e := key_cost s o hn
  have f := test_cost s o hn
  have g := candidate_rows s hn
  have i := empty_cells s o hn
  have j := sum_cols s
  have k := matrix_cost s hn o
  have l := frame_cost (resultClock s o) hn
  have m := color_cost (resultClock s o) hn
  have n := write_cost (palette s o) hn
  unfold internal
  omega


end
end FlowShop.RunFlow

