import JointOccupancy
namespace FlowShop.CurrentPaths.Joint.Occupancy
open Finset Real Records Records.Sample Table Trace FlowShop.Entropy
noncomputable section
variable {J T : ℕ} {x y z q M : ℝ}
theorem compare (p : 0 < z) (h : 0 < M) (hq : 1 ≤ 2*M*q) :
    term z q ≤ z*log 2+z*log (M*z) := by
  have q0 : 0 < q := pos_of_mul_pos_right (by linarith : 0 < 2*M*q) (by positivity)
  have e := log_nonneg hq
  rw [log_mul (by positivity) q0.ne',log_mul (by norm_num) h.ne'] at e
  unfold term FlowShop.Entropy.h
  rw [log_mul h.ne' p.ne']
  linarith [mul_nonneg p.le e]

def charge (a : Sample (Fin J) T) (z : Cell J T) : ℝ :=
  if z.2.val < T+1 then
    a.F z * phi (1+u a z.1 (z.2.val-1)) (1+u a z.1 z.2.val) else 0
theorem kl_initial (a : Sample (Fin J) T) (A : Finset (ℕ × ℕ))
    (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t)
    (allowed : ∀ x t, (a.step x t).val < T+1 → ((a.label x).val,(a.step x t).val) ∈ A)
    (uniform : ∀ i, a.base i ≤ 1/J)
    (hj : 0 < J) (small : (A.card:ℝ) / J < a.S) :
    Reveal.kl a.F (refLaw A a.S) ≤ (log 2+1) + ∑ z, charge a z := by
  have jp : 0 < (J:ℝ) := by positivity
  have sp := a.sp
  have wp := total_pos (T:=T) A hj sp
  have bound : totalWeight A J T a.S ≤ 2*((J:ℝ)*a.S) := by
    have card : ((slots J T A).card:ℝ) ≤ A.card := by exact_mod_cast slot_count A
    unfold totalWeight
    linarith [(div_lt_iff₀ jp).mp small]
  have localBound (z : Cell J T) : term (a.F z) (refLaw A a.S z) ≤
      a.F z*(log 2+1)+charge a z := by
    rcases (a.nn z).eq_or_lt with e|p
    · simp [charge,← e,term_zero]
    by_cases f : z.2.val < T+1
    · have nz : z.2 ≠ Fin.last (T+1) := fun e => by rw [e] at f; exact lt_irrefl _ f
      have pair : strip z ∈ A := a.support (fun i t => (i.val,t.val) ∈ A) allowed z p f
      have m : z ∈ slots J T A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,f⟩,pair⟩
      have lower : 1 ≤ 2*((J:ℝ)*a.S)*refLaw A a.S z := by
        simp only [refLaw,weight,if_pos m,if_neg nz,add_zero,← mul_div_assoc,mul_one]
        exact (one_le_div wp).mpr bound
      have b := dominates a strict z f
      have r := read_log_bound p (mul_pos jp sp) (le_add_of_nonneg_right
        (nonneg a z.1 (z.2.val-1))) (le_add_of_nonneg_right (nonneg a z.1 z.2.val))
        (by simpa using b)
      rw [charge,if_pos f]
      linarith [compare p (mul_pos jp sp) lower]
    · have e : z.2 = Fin.last (T+1) := by
        apply Fin.ext
        have := z.2.isLt
        rw [Fin.val_last]; omega
      have m : z ∉ slots J T A := fun h => f (mem_filter.mp (mem_filter.mp h).1).2
      have lower : 1 ≤ 2*(J:ℝ)*refLaw A a.S z := by
        simp only [refLaw,weight,if_neg m,if_pos e,zero_add,← mul_div_assoc]
        rw [one_le_div wp,mul_assoc]; exact bound
      have l : a.F z ≤ 1/J := by
        have t := single_le_sum (s:=univ) (f:=fun i => a.F (z.1,i))
          (fun _ _ => a.nn _) (mem_univ z.2)
        rw [a.marginal] at t
        exact t.trans (uniform _)
      have ln : log (J*a.F z) ≤ 0 := log_nonpos (by positivity)
        (by rw [mul_comm]; exact (le_div_iff₀ jp).mp l)
      rw [charge,if_neg f]
      linarith [compare p jp lower,mul_nonpos_of_nonneg_of_nonpos p.le ln]
  refine (sum_le_sum (s:=univ) (fun z _ => localBound z)).trans ?_
  rw [sum_add_distrib,← sum_mul,a.total,one_mul]
end
end FlowShop.CurrentPaths.Joint.Occupancy

