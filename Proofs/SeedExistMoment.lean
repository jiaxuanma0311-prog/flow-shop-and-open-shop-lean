import SeedNet

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A R P : Type} [Fintype A] [Nonempty A] [Fintype R] [Nonempty R] [Fintype P]

/-- An exponential bound that avoids an analytic concentration theorem.
    It follows by applying the tangent inequality at a negative argument. -/
theorem tangent {x t : ℝ} (hx : 0 ≤ x) (xb : x ≤ 1) (ht : 0 ≤ t) :
    exp (t*x-t^2) ≤ 1 + t*x := by
  have one : 0 ≤ t*x := mul_nonneg ht hx
  have sq : (t*x)^2 ≤ t^2 := pow_le_pow_left₀ one (mul_le_of_le_one_right ht xb) _
  have h : 1 ≤ (1+t*x) * exp (-(t*x-t^2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    nlinarith [mul_nonneg one (sq_nonneg t)]
  rwa [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at h

omit [Nonempty A] in
theorem mean_scale (a : ℝ) (f : A → ℝ) : mean (fun x => a*f x) = a * mean f := by
  rw [mean,←mul_sum,mean,mul_div_assoc]

theorem moment (f : A → ℝ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    mean (fun x => exp (t*(f x-mean f)-t^2)) ≤ 1 := by
  have calc1 (x : A) : exp (t*(f x-mean f)-t^2) ≤ exp (-(t*mean f))*(1+t*f x) := by
    rw [show t*(f x-mean f)-t^2 = -(t*mean f) + (t*f x-t^2) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (tangent (hn x) (hb x) ht) (exp_pos _).le
  refine le_trans (mean_mono calc1) ?_
  rw [mean_scale,mean_add,mean_const,mean_scale,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,add_comm]
  exact Real.add_one_le_exp _

omit [Nonempty A] [Nonempty R] in
theorem independent [DecidableEq R] (f : A → ℝ) :
    mean (fun x : R → A => exp (∑ i, f (x i))) = mean (fun a => exp (f a)) ^ Fintype.card R := by
  simp only [mean,exp_sum,Fintype.card_fun,Nat.cast_pow,div_pow]
  rw [← Fintype.prod_sum (fun _ : R => fun a : A => exp (f a))]
  simp

/-- All samples are equally likely functions. Their coordinates are iid,
    and the same one sample must control every test. -/
theorem simultaneous (f : P → A → ℝ)
    (hn : ∀ p x, 0 ≤ f p x) (hb : ∀ p x, f p x ≤ 1)
    {δ : ℝ} (hd : 0 < δ)
    (count : (Fintype.card P : ℝ) ≤ exp (Fintype.card R * δ^2 / 4)) :
    ∃ x : R → A, ∀ p, mean (fun i => f p (x i)) ≤ mean (f p) + δ := by
  let g (p : P) (a : A) := δ/2*(f p a - mean (f p)) - (δ/2)^2
  let m (x : R → A) (p : P) := exp (∑ i, g p (x i))
  have bounded (p : P) : mean (fun x => m x p) ≤ 1 := by
    rw [show (fun x => m x p) = (fun x : R → A => exp (∑ i, g p (x i))) by rfl,
      independent]
    have nn : 0 ≤ mean (fun a => exp (g p a)) := by unfold mean; positivity
    exact pow_le_one₀ nn (moment (f p) (hn p) (hb p) (by positivity))
  have total : mean (fun x => ∑ p, m x p) ≤ mean (fun _ : R → A => (Fintype.card P:ℝ)) := by
    rw [mean_const,mean_sum]
    simpa using sum_le_sum (s:=univ) (fun p _ => bounded p)
  have pos : 0 < (Fintype.card (R → A):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean,mean,div_le_div_iff_of_pos_right pos] at total
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨x,fun p => ?_⟩
  have h : exp (∑ i, g p (x i)) ≤ exp (Fintype.card R * δ^2 / 4) :=
    (single_le_sum (f:=m x) (fun _ _ => (exp_pos _).le) (mem_univ p)).trans (hx.trans count)
  rw [exp_le_exp] at h
  simp only [g,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  have pr : 0 < (Fintype.card R:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean,div_le_iff₀ pr]
  apply le_of_mul_le_mul_left _ hd
  linarith

#print axioms simultaneous

end Existence
end
end FlowShop.CurrentPaths.Seed
