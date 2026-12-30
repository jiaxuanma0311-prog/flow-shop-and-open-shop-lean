import Potential
import Adaptive
/-! Grouped potential for Appendix A.3, using arbitrary occupancy
endpoints. In contrast to the earlier lemma there is no requirement
that the terminal occupancy be zero. X and x include the additive 1. -/
namespace FlowShop.CurrentPaths
open Real Finset FlowShop.Entropy
noncomputable section
variable {I : Type} [Fintype I]

def gap (x : I → ℝ) (X : ℝ) := (∑ i, prim (x i)) - (Fintype.card I : ℝ)*prim X

theorem gap_nn {x : I → ℝ} {X : ℝ} (a : ∀ i, 0 ≤ x i) (b : 0 < X)
    (mean : ∑ i, x i = (Fintype.card I : ℝ)*X) :
    0 ≤ gap x X := by
  have t := sum_le_sum (s:=univ) (fun i _ => tangent (a i) b)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,mean,sum_const,card_univ,nsmul_eq_mul] at t
  unfold gap prim
  rw [sum_sub_distrib,mean]
  unfold h at *
  linarith

theorem integral_gap (m x y : I → ℝ) {M X Y : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hM : 0 ≤ M) (hX : 0 < X) (hY : 0 < Y)
    (mm : ∑ i, m i = (Fintype.card I : ℝ)*M)
    (xm : ∑ i, x i = (Fintype.card I : ℝ)*X)
    (ym : ∑ i, y i = (Fintype.card I : ℝ)*Y) :
    ∑ i, m i * (phi (x i) (y i) - phi X Y) ≤ gap m M := by
  have h₁ := child_integral m m x y (Equiv.refl I)
    (l:=1) (A:=0) zero_le_one le_rfl le_rfl hm hM hx hy hX hY mm xm ym
    (by intro i; simp)
  simp only [sub_self,zero_mul,zero_add,one_mul,sum_sub_distrib] at h₁
  simp only [gap,prim,mul_sub,sum_sub_distrib,← sum_mul,mm]
  linarith

theorem exact_change (x y : I → ℝ) {X Y : ℝ}
    (xm : ∑ i, x i = (Fintype.card I : ℝ)*X)
    (ym : ∑ i, y i = (Fintype.card I : ℝ)*Y) :
    ∑ i, (y i - x i)*(phi (x i) (y i) - phi X Y) = gap y Y - gap x X := by
  simp only [mul_sub,difference,sum_sub_distrib,← sum_mul,xm,ym,gap]
  linear_combination - (Fintype.card I : ℝ) * difference X Y

theorem grouped_step (m e z x y : I → ℝ) {M X Y D l : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hx : ∀ i, 1 ≤ x i) (hy : ∀ i, 1 ≤ y i)
    (hM : 0 ≤ M) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (bx : ∀ i, x i ≤ D) (by' : ∀ i, y i ≤ D) (bX : X ≤ D) (bY : Y ≤ D)
    (mm : ∑ i, m i = (Fintype.card I : ℝ)*M)
    (xm : ∑ i, x i = (Fintype.card I : ℝ)*X)
    (ym : ∑ i, y i = (Fintype.card I : ℝ)*Y)
    (decomp : ∀ i, z i = m i + e i - l * (y i - x i)) :
    ∑ i, z i * (phi (x i) (y i) - phi X Y) ≤
      gap m M + (∑ i, |e i|)*log D - l * (gap y Y - gap x X) := by
  have int := integral_gap m x y hm (fun i => lt_of_lt_of_le zero_lt_one (hx i))
    (fun i => lt_of_lt_of_le zero_lt_one (hy i)) hM
    (lt_of_lt_of_le zero_lt_one hX) (lt_of_lt_of_le zero_lt_one hY) mm xm ym
  have err (i : I) : e i * (phi (x i) (y i) - phi X Y) ≤ |e i| * log D := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    obtain ⟨al,ar⟩ := phi_bounds (hx i) (hy i) (bx i) (by' i)
    obtain ⟨bl,br⟩ := phi_bounds hX hY bX bY
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  have e₁ := sum_le_sum (s:=univ) (fun i _ => err i)
  rw [← sum_mul] at e₁
  simp only [decomp,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum]
  have eq := exact_change x y xm ym
  simp only [sub_mul,sum_sub_distrib] at eq
  rw [eq]
  exact sub_le_sub (add_le_add int e₁) le_rfl

theorem grouped_potential {n : ℕ} (m e z x : ℕ → I → ℝ) (M X : ℕ → ℝ) {D l : ℝ}
    (lp : 0 ≤ l) (init : ∀ i, x 0 i = 1) (init' : X 0 = 1)
    (hx : ∀ t ≤ n, ∀ i, 1 ≤ x t i) (hX : ∀ t ≤ n, 1 ≤ X t)
    (bx : ∀ t ≤ n, ∀ i, x t i ≤ D) (bX : ∀ t ≤ n, X t ≤ D)
    (hm : ∀ t < n, ∀ i, 0 ≤ m t i) (hM : ∀ t < n, 0 ≤ M t)
    (xm : ∀ t ≤ n, ∑ i, x t i = (Fintype.card I : ℝ)*X t)
    (mm : ∀ t < n, ∑ i, m t i = (Fintype.card I : ℝ)*M t)
    (decomp : ∀ t < n, ∀ i, z t i = m t i + e t i - l * (x (t+1) i - x t i)) :
    ∑ t ∈ range n, ∑ i, z t i * (phi (x t i) (x (t+1) i) - phi (X t) (X (t+1))) ≤
      ∑ t ∈ range n, (gap (m t) (M t) + (∑ i, |e t i|)*log D) := by
  have step (t) (ht : t ∈ range n) :=
    let p := mem_range.mp ht
    grouped_step (m t) (e t) (z t) (x t) (x (t+1)) (hm t p) (hx t p.le) (hx _ p)
      (hM t p) (hX t p.le) (hX _ p) (bx t p.le) (bx _ p) (bX t p.le) (bX _ p)
      (mm t p) (xm t p.le) (xm _ p) (decomp t p)
  have final := gap_nn (fun i => le_trans zero_le_one (hx n le_rfl i))
    (lt_of_lt_of_le zero_lt_one (hX n le_rfl)) (xm n le_rfl)
  have start : gap (x 0) (X 0) = 0 := by simp [gap,init,init']
  refine (sum_le_sum step).trans ?_
  rw [sum_sub_distrib,← mul_sum,sum_range_sub (fun t => gap (x t) (X t)),start,sub_zero]
  exact sub_le_self _ (mul_nonneg lp final)

theorem block_oscillation {v w S : ℝ} (v0 : 0 ≤ v) (vw : v ≤ w) (ws : w ≤ S) :
    w * (log (1+w) - log (1+v)) ≤ (1+log (1+S))*(w-v) := by
  have vp : 0 < 1+v := by linarith
  have wp : 0 < 1+w := by linarith
  have logv := Real.log_nonneg (by linarith : 1 ≤ 1+v)
  have logw := Real.log_le_log wp (show 1+w ≤ 1+S by linarith)
  have logwv := Real.log_le_log vp (show 1+v ≤ 1+w by linarith)
  have eq := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos wp vp)) vp.le
  rw [Real.log_div wp.ne' vp.ne',mul_sub (1+v) ((1+w)/(1+v)),
    mul_div_cancel₀ _ vp.ne'] at eq
  linarith [mul_le_mul_of_nonneg_right
    (show log (1+w) - log (1+v) ≤ log (1+S) by linarith) (sub_nonneg.mpr vw)]

theorem read_log_bound {z x y S : ℝ} (p : 0 < z) (sp : 0 < S)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (occ : S*z ≤ x-1) :
    z * log (S*z) ≤ z + z*phi x y := by
  have low := phi_lower (by linarith : 0 < x) (by linarith : 0 < y)
  have high := Real.log_le_log (mul_pos sp p) (show S*z ≤ x by linarith)
  linarith [mul_le_mul_of_nonneg_left (show log (S*z) ≤ 1+phi x y by linarith) p.le]

end
end FlowShop.CurrentPaths