import JointBinaryGap
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

variable {T : ℕ}

/-- The slot sum omits exactly the absorbing clock value. -/
theorem slot_le (f : Clock T → ℝ) (nn : ∀ i, 0 ≤ f i) :
    ∑ t ∈ range (T+1), f (atSlot T t) ≤ ∑ i, f i := by
  have inj : Set.InjOn (atSlot T) ↑(range (T+1)) := by
    intro x hx y hy h
    have eq := congrArg Fin.val h
    rw [atSlot_val (mem_range.mp hx).le,atSlot_val (mem_range.mp hy).le] at eq
    exact eq
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)

def twin (x y : ℝ) (i : Bool) := if i then x else y

theorem twin_gap (x y : ℝ) :
    gap (twin x y) ((x+y)/2) = fork x y := by
  simp only [gap,FlowShop.Entropy.prim,Fintype.sum_bool,twin,↓reduceIte,
    Bool.false_eq_true,Fintype.card_bool,Nat.cast_ofNat]
  rw [div_eq_mul_inv, scaled_h]
  unfold fork FlowShop.Entropy.h
  rw [Real.log_inv]
  ring

theorem twin_mean (x y : ℝ) :
    ∑ i, twin x y i = (Fintype.card Bool : ℝ)*((x+y)/2) := by
  simp [Fintype.sum_bool,twin]
  ring

end
end FlowShop.CurrentPaths.Joint.Survival
