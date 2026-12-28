import Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Interpolate 1+p linearly on a unit interval. The exact integral
formula also handles a constant segment by continuity. -/
namespace FlowShop.Entropy
open Real Finset MeasureTheory intervalIntegral

noncomputable def seg (x y t : ℝ) := (y-x)*t + x
noncomputable def phi (x y : ℝ) := ∫ t in (0:ℝ)..1, log (seg x y t)
noncomputable def prim (x : ℝ) := h x - x

theorem seg_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < seg x y t := by
  unfold seg
  rcases le_total x y with le | le
  · nlinarith [ht.1]
  · nlinarith [ht.2]

theorem seg_integrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t => log (seg x y t)) volume 0 1 := by
  have cont : Continuous (seg x y) :=
    (continuous_const.mul continuous_id).add continuous_const
  apply ContinuousOn.intervalIntegrable
  apply cont.continuousOn.log
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact (seg_pos hx hy ht).ne'

theorem phi_const (x : ℝ) : phi x x = log x := by
  simp [phi,seg,intervalIntegral.integral_const]

/-- The primitive of log at consecutive endpoints. -/
theorem difference (x y : ℝ) : (y-x)*phi x y = prim y - prim x := by
  by_cases same : y = x
  · subst y; simp
  have nz : y-x ≠ 0 := sub_ne_zero.mpr same
  unfold phi seg
  rw [integral_comp_mul_add Real.log nz,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ nz,
    one_mul,mul_zero,mul_one,zero_add,sub_add_cancel,integral_log]
  unfold prim h
  ring

theorem phi_between {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (le : x ≤ y) :
    log x ≤ phi x y ∧ phi x y ≤ log y := by
  rcases le.eq_or_lt with eq | lt
  · subst y; simp [phi_const]
  have a := tangent hy.le hx
  have b := tangent hx.le hy
  have t := difference x y
  unfold prim h at *
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith

theorem phi_symm (x y : ℝ) : phi x y = phi y x := by
  by_cases eq : y = x
  · subst y; rfl
  apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
  linarith [difference x y, difference y x]

theorem phi_bounds {x y M : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ax : x ≤ M) (ay : y ≤ M) :
    0 ≤ phi x y ∧ phi x y ≤ log M := by
  have px := lt_of_lt_of_le zero_lt_one hx
  have py := lt_of_lt_of_le zero_lt_one hy
  rcases le_total x y with le | le
  · obtain ⟨a,b⟩ := phi_between px py le
    exact ⟨(log_nonneg hx).trans a,b.trans (log_le_log py ay)⟩
  · rw [phi_symm]
    obtain ⟨a,b⟩ := phi_between py px le
    exact ⟨(log_nonneg hy).trans a,b.trans (log_le_log px ax)⟩

/-- This gives exactly the -1 term in the leaf estimate. -/
theorem phi_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - 1 ≤ phi x y := by
  rcases lt_or_ge y x with lt | le
  · have t := difference x y
    unfold prim h at t
    have bound := mul_le_mul_of_nonneg_left (log_le_log hy lt.le) hy.le
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith
  · linarith [(phi_between hx hy le).1]

/-- Exact cancellation for retained calls. Endpoints are the values of
1+p on the integer time grid, including the two outer endpoints. -/
theorem conservation (a b X : ℕ → ℝ) {R : ℝ} {n : ℕ}
    (pos : 0 < R) (closed : X n = X 0)
    (step : ∀ i, i < n → X (i+1) - X i = R * (a i-b i)) :
    ∑ i ∈ range n, (a i-b i) * phi (X i) (X (i+1)) = 0 := by
  apply mul_left_cancel₀ pos.ne'
  rw [mul_zero, mul_sum]
  refine Eq.trans (sum_congr rfl (g:=fun i => prim (X (i+1)) - prim (X i)) ?_) ?_
  · intro i hi
    rw [← mul_assoc,← step i (mem_range.mp hi),difference]
  · rw [sum_range_sub (fun i => prim (X i)),closed,sub_self]

/-- Passage from retained to unrestricted flows, without assuming
that deleted calls have the same input and output distributions. -/
theorem deleted_error (a b u v X : ℕ → ℝ) {R D : ℝ} {n : ℕ}
    (pos : 0 < R) (closed : X n = X 0)
    (step : ∀ i, i < n → X (i+1)-X i = R * (u i-v i))
    (lower : ∀ i, i ≤ n → 1 ≤ X i) (upper : ∀ i, i ≤ n → X i ≤ D)
    (input : ∀ i, i < n → u i ≤ a i) (output : ∀ i, i < n → v i ≤ b i) :
    |∑ i ∈ range n, (a i-b i)*phi (X i) (X (i+1))| ≤
      (∑ i ∈ range n, (a i-u i + (b i-v i)))*log D := by
  have eq := conservation u v X pos closed step
  rw [← sub_zero (∑ i ∈ range n, (a i-b i)*phi (X i) (X (i+1))),← eq,
    ← sum_sub_distrib,sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i hi
  have lt := mem_range.mp hi
  obtain ⟨l,h⟩ := phi_bounds (lower i lt.le) (lower (i+1) lt)
    (upper i lt.le) (upper (i+1) lt)
  rw [← sub_mul,abs_mul,abs_of_nonneg l]
  apply mul_le_mul _ h l (by linarith [input i lt,output i lt])
  exact abs_le.mpr ⟨by linarith [input i lt],by linarith [output i lt]⟩

end FlowShop.Entropy
