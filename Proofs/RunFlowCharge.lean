import RunFlowCascade

/-! The call counts below refer to the same arguments as the recursion,
    including their start times and the shortened row index set. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


open FlowShop
variable {ω M : ℝ}

def clock (s : Shop) (o : Oracle ω M) (l : Round s) :=
  (build s).clk (finalSigns s o) (l.val+1)

def rowCount (s : Shop) (o : Oracle ω M) (l : Round s) :=
  (live (l.val+1) (clock s o l)).card

def charges (s : Shop) (o : Oracle ω M) (l : Round s) :=
  (call o (l.val+1) (clock s o l)).2

theorem row_count (s : Shop) (hn : 0 < s.n) (o : Oracle ω M) (l : Round s) :
    rowCount s o l ≤ (s.n*s.m)^2 := by
  rw [sq]
  exact (live_small _ _).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn))

theorem charged (s : Shop) (hn : 0 < s.n) (o : Oracle ω M) (l : Round s) :
    (charges s o l:ℝ) ≤ M*((rowCount s o l:ℝ)*cols s l +
      (cols s l:ℝ)^(ω+2)*Real.log (2*(cols s l:ℝ))^3) := by
  have b := o.cost _ _ (mat (l.val+1) (clock s o l)) (norm _ _) (columns_pos hn l)
  rw [Fintype.card_coe] at b
  exact b

def oracleFactor (ω M : ℝ) :=
  M*(1*20 + OperationCount.factor ω * (20:ℝ)^OperationCount.exponent)

theorem oracle_total (s : Shop) (hn : 0 < s.n) (o : Oracle ω M)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    ((∑ l, charges s o l : ℕ):ℝ) ≤
      oracleFactor ω M * ((s.n*s.m:ℕ):ℝ)^OperationCount.exponent := by
  have u (l : Round s) : (rowCount s o l:ℝ) ≤ 1*((s.n*s.m:ℕ):ℝ)^2 := by
    rw [one_mul]
    exact_mod_cast row_count s hn o l
  have v : ∑ l, (cols s l:ℝ) ≤ 20*((s.n*s.m:ℕ):ℝ) := by
    exact_mod_cast sum_cols s
  have a := OperationCount.total_operations (rowCount s o) (cols s) (charges s o)
    hn s.pos lo hi (U:=1) (B:=20) (A:=0) (other:=0)
    (by norm_num) (by norm_num) hm le_rfl (columns_pos hn) u v
    (charged s hn o) (by simp)
  simpa only [zero_add,oracleFactor] using a


end
end FlowShop.RunFlow

