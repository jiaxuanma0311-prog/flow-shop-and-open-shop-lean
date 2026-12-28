import BlockEnd
import OperationCount

/-! Dimensions of the actual calls in a cascade. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


open FlowShop.OperationCount
open FlowShop

variable {s : Shop}

abbrev Round (s : Shop) := Fin (build s).H
abbrev Signs (s : Shop) := Paths.Signs (J:=Fin s.n)
def cols (s : Shop) (l : Round s) := Fintype.card ((build s).Col (l.val+1))
def rows (s : Shop) (f : Signs s) (l : Round s) :=
  ((build s).used (l.val+1) ((build s).clk f (l.val+1))).card

theorem columns_pos (hn : 0 < s.n) (l : Round s) : 1 ≤ cols s l := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨⟨0,hn⟩,⟨0,Nat.succ_pos _⟩⟩⟩

theorem sum_cols (s : Shop) : ∑ l, cols s l ≤ 20 * (s.n*s.m) := by
  unfold cols
  rw [Fin.sum_univ_eq_sum_range (fun j => Fintype.card ((build s).Col (j+1)))]
  exact compressed_cost s

theorem entries (s : Shop) (f : Signs s) :
    ∑ l, rows s f l * cols s l ≤ 20*(s.n*s.m)^2 := by
  have w (l : Round s) : rows s f l * cols s l ≤ s.n*s.m * cols s l :=
    Nat.mul_le_mul_right _ (compressed_rows s _ _)
  apply le_trans (sum_le_sum (fun l _ => w l))
  rw [← mul_sum]
  exact le_trans (Nat.mul_le_mul_left _ (sum_cols s)) (le_of_eq (by ring))

theorem actual_operations (f : Signs s) (calls : Round s → ℕ) {ω M U : ℝ} {other : ℕ}
    (hn : 0 < s.n) (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) (hu : 0 ≤ U)
    (oracle : ∀ i, (calls i:ℝ) ≤ M*((rows s f i:ℝ)*cols s i +
      (cols s i:ℝ)^(ω+2)*Real.log (2*(cols s i:ℝ))^3))
    (over : (other:ℝ) ≤ U*((s.n*s.m:ℕ):ℝ)^3) :
    ((other + ∑ i, calls i : ℕ):ℝ) ≤
      (U + M*(1*20 + OperationCount.factor ω * (20:ℝ)^OperationCount.exponent)) *
        ((s.n*s.m:ℕ):ℝ)^OperationCount.exponent := by
  apply total_operations (rows s f) (cols s) calls hn s.pos lo hi (U:=1) (B:=20)
    (by norm_num) (by norm_num) hm hu (columns_pos hn) _ _ oracle over
  · intro i
    rw [one_mul]
    have a : rows s f i ≤ s.n*s.m := compressed_rows s _ _
    have b : 0 < s.n*s.m := Nat.mul_pos hn s.pos
    exact_mod_cast a.trans (show s.n*s.m ≤ (s.n*s.m)^2 by rw [sq]; exact Nat.le_mul_of_pos_left _ b)
  · exact_mod_cast sum_cols s


end
end FlowShop.Whole

