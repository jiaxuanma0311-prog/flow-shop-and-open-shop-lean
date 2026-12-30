import T2.PathMass
import Adaptive
namespace FinalT2.Path
open FlowShop.CurrentPaths FlowShop.Entropy Real Finset
noncomputable section

theorem geometric_mgf {p t : ℝ} (hp : 0 < p) (hu : p ≤ 1) (ht : t < 1) :
    HasSum (fun i : ℕ => geomAtom p i * exp (t * (p*(i+1:ℝ))))
      (p/(exp (-(t*p))-1+p)) ∧ p/(exp (-(t*p))-1+p) ≤ 1/(1-t) := by
  have den : 0 < exp (-(t*p))-1+p := by
    nlinarith [add_one_le_exp (-(t*p))]
  have q : 0 ≤ (1-p)*exp (t*p) := mul_nonneg (sub_nonneg.mpr hu) (exp_pos _).le
  have lt : (1-p)*exp (t*p) < 1 := by
    rw [← lt_div_iff₀ (exp_pos _), one_div, ← exp_neg]
    linarith
  constructor
  · have base := (hasSum_geometric_of_lt_one q lt).mul_left (p*exp (t*p))
    have eq : p*exp (t*p)*(1-(1-p)*exp (t*p))⁻¹ = p/(exp (-(t*p))-1+p) := by
      rw [←div_eq_mul_inv,div_eq_div_iff (by linarith) den.ne']
      rw [exp_neg]
      field_simp
      ring
    rw [eq] at base
    refine base.congr_fun ?_
    intro n
    rw [geomAtom,mul_pow,show t*(p*(n+1:ℝ))= t*p + n*(t*p) by ring,exp_add,exp_nat_mul]
    ring
  · rw [div_le_div_iff₀ den (by linarith)]
    linarith [add_one_le_exp (-(t*p))]

theorem variational {Ω : Type} (a q Y : Ω → ℝ) {t y d z : ℝ}
    (nn : ∀ i, 0 ≤ a i) (nq : ∀ i, 0 ≤ q i) (ac : ∀ i, 0 < a i → 0 < q i)
    (one : HasSum a 1) (mean : HasSum (fun i => a i*Y i) y) (yp : 0 < y)
    (kl : HasSum (fun i => term (a i) (q i)) d)
    (mgf : HasSum (fun i => q i * exp (t*Y i)) z) (up : z ≤ y) :
    t*y - log y ≤ d := by
  have h : t*y - 1*log y ≤ d - 1 + z/y := by
    refine hasSum_le ?_ (((mean.mul_left t).sub (one.mul_right (log y))))
      ((kl.sub one).add (mgf.div_const y))
    intro i
    rcases (nn i).eq_or_lt with h|h
    · rw [←h,term_zero,zero_mul,mul_zero,zero_mul,sub_zero,zero_add]
      exact div_nonneg (mul_nonneg (nq i) (exp_pos _).le) yp.le
    · have u := weighted_tangent (nn i) (ac i h) (exp_pos (t*Y i)) yp
      rw [log_exp] at u
      unfold term
      linarith
  linarith [(div_le_one yp).mpr up]

theorem equation16 {p y d : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (a : ℕ → ℝ) (nn : ∀ i, 0 ≤ a i) (ac : ∀ i, 0 < a i → 0 < geomAtom p i)
    (one : HasSum a 1) (mean : HasSum (fun i => a i*(p*(i+1:ℝ))) y) (yp : 0 < y)
    (kl : HasSum (fun i => term (a i) (geomAtom p i)) d) :
    y-1-log y ≤ d ∧ (√y-1)^2 ≤ y-1-log y := by
  let t := 1 - 1/y
  have ht : t < 1 := sub_lt_self _ (by positivity)
  obtain ⟨mg,up⟩ := geometric_mgf hp hu ht
  have v : 1/(1-t) = y := by unfold t; field_simp
  have h := variational a (geomAtom p) (fun i => p*(i+1:ℝ)) nn
    (fun i => mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hu) _))
    ac one mean yp kl mg (up.trans_eq v)
  have u : t*y = y-1 := by unfold t; field_simp
  rw [u] at h
  refine ⟨h,?_⟩
  have le := log_le_sub_one_of_pos (sqrt_pos.mpr yp)
  rw [log_sqrt yp.le] at le
  nlinarith [sq_sqrt yp.le]

#print axioms geometric_mgf
#print axioms equation16
end
end FinalT2.Path

