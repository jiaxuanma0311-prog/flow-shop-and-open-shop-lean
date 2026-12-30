import SeedExistBudget

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A R D : Type} [Fintype A] [Nonempty A] [Fintype R] [Nonempty R] [Fintype D]

/-- A finite iid tail estimate. The weaker constant 1/4 in the exponent
    already suffices at the manuscript's row count. -/
theorem upper_tail [DecidableEq R] (f : A → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    mean (fun x : R → A => if mean f + δ < mean (fun i => f (x i)) then 1 else 0) ≤
    exp (-(Fintype.card R * δ^2 / 4)) := by
  let g (a : A) := δ/2*(f a - mean f) - (δ/2)^2
  let t : ℝ := Fintype.card R * δ^2 / 4
  have point (x : R → A) : (if mean f + δ < mean (fun i => f (x i)) then 1 else 0) ≤
      exp (-t) * exp (∑ i, g (x i)) := by
    split
    · rename_i bad
      have pr : 0 < (Fintype.card R:ℝ) := by exact_mod_cast Fintype.card_pos
      change mean f + δ < (∑ i, f (x i)) / Fintype.card R at bad
      rw [lt_div_iff₀ pr] at bad
      rw [← exp_add, Real.one_le_exp_iff]
      simp only [g,t,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
      linarith [mul_lt_mul_of_pos_left bad hd]
    · exact mul_nonneg (exp_pos _).le (exp_pos _).le
  refine le_trans (mean_mono point) ?_
  rw [mean_scale,independent]
  apply mul_le_of_le_one_right (exp_pos _).le
  have nn : 0 ≤ mean (fun a => exp (g a)) := by unfold mean; positivity
  exact pow_le_one₀ nn (moment f hn hb (by positivity))

theorem union_tail [DecidableEq R] (f : D → A → ℝ)
    (hn : ∀ d x, 0 ≤ f d x) (hb : ∀ d x, f d x ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    mean (fun x : R → A =>
        if ∃ d, mean (f d) + δ < mean (fun i => f d (x i)) then 1 else 0) ≤
      Fintype.card D * exp (-(Fintype.card R * δ^2 / 4)) := by
  let fail (x : R → A) (d : D) : ℝ :=
    if mean (f d) + δ < mean (fun i => f d (x i)) then 1 else 0
  have nn (x : R → A) (d : D) : 0 ≤ fail x d := by unfold fail; split <;> norm_num
  refine le_trans (b:=mean (fun x => ∑ d, fail x d)) (mean_mono ?_) ?_
  · intro x
    split
    · rename_i h
      obtain ⟨d,bad⟩ := h
      have eq : fail x d = 1 := if_pos bad
      exact eq.symm.le.trans (single_le_sum (f:=fail x) (fun i _ => nn x i) (mem_univ d))
    · exact sum_nonneg (fun i _ => nn x i)
  · rw [mean_sum]
    have all := sum_le_sum (s:=univ) (fun d _ => upper_tail (R:=R) (f d) (hn d) (hb d) hd)
    simpa only [sum_const,card_univ,nsmul_eq_mul,fail] using all

#print axioms upper_tail
#print axioms union_tail

end Existence
end
end FlowShop.CurrentPaths.Seed
