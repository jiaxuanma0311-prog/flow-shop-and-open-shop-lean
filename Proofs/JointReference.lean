import JointAverage
namespace FlowShop.CurrentPaths.Joint.Table
open Finset Real
noncomputable section
variable {J T L P : ℕ} {s : ℝ}

/-- The product comparison law gives weight 1 also to the initial time 0,
which is a point of the clock type but never a successful read. -/
def allWeight (s : ℝ) (z : Cell J T) : ℝ :=
  1 + if z.2 = Fin.last (T+1) then s-1 else 0
def denom (J T : ℕ) (s : ℝ) := J*((T:ℝ)+1+s)
def product (s : ℝ) (z : Cell J T) := allWeight s z / denom J T s
theorem product_pos (hj : 0 < J) (sp : 0 < s) (z : Cell J T) : 0 < product s z := by
  refine div_pos ?_ (by unfold denom; positivity)
  unfold allWeight
  split <;> linarith

theorem product_norm (hj : 0 < J) (sp : 0 < s) :
    ∑ z : Cell J T, product s z = 1 := by
  unfold product
  rw [← sum_div,div_eq_iff (by unfold denom; positivity : denom J T s ≠ 0),one_mul]
  rw [Fintype.sum_prod_type]
  simp [allWeight,sum_add_distrib,Clock,denom]
  ring

theorem product_ratio (A : Finset (ℕ × ℕ)) (hj : 0 < J) (sp : 0 < s)
    (hp : 1 ≤ P) (hl : 1 ≤ L) (ls : (L:ℝ)/6 ≤ s)
    (z : Cell J (L*P)) :
    refLaw A s z ≤ 13*(√(P:ℝ))^2*product s z := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h : denom J (L*P) s ≤ 13*(P:ℝ)*totalWeight A J (L*P) s := by
    have e : ((L*P:ℕ):ℝ)+1+s ≤ 13*P*s := by
      rw [Nat.cast_mul]; nlinarith [mul_le_mul_of_nonneg_right ls (Nat.cast_nonneg P)]
    unfold denom totalWeight
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg J)).trans
      (by linarith only [mul_nonneg (Nat.cast_nonneg P : (0:ℝ) ≤ P) (Nat.cast_nonneg (slots J (L*P) A).card)])
  have w : weight A s z ≤ allWeight s z := by
    by_cases e : z.2 = Fin.last (L*P+1)
    · have m : z ∉ slots J (L*P) A := by
        intro u
        have v := (mem_filter.mp (mem_filter.mp u).1).2
        rw [e] at v
        exact lt_irrefl _ v
      simp [allWeight,weight,m,e]
    · unfold allWeight weight
      rw [if_neg e,if_neg e]
      split <;> norm_num
  have np : 0 ≤ allWeight s z := by unfold allWeight; split <;> linarith
  rw [sq_sqrt (Nat.cast_nonneg _),product,refLaw,← mul_div_assoc,
    div_le_div_iff₀ (total_pos A hj sp) (by unfold denom; positivity)]
  exact (mul_le_mul_of_nonneg_right w (by unfold denom; positivity)).trans
    ((mul_le_mul_of_nonneg_left h np).trans_eq (by ring))
end
end FlowShop.CurrentPaths.Joint.Table
