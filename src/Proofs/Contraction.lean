import Chi
/-! The two pointwise contractions in (10). The argument at zero mass
uses χ 0 0 = 0 and the variational formula, so no density is needed. -/
namespace FlowShop.CurrentPaths
noncomputable section
open Finset

theorem χ_gap {u x y : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y) :
    (χ u x + χ u y)/2 ≤ χ u ((x+y)/2) + 2*χ x y := by
  rcases a.eq_or_lt with r|r
  · have eq (z : ℝ) : χ 0 z = z := by
      by_cases h : z = 0
      · simp [χ,h]
      unfold χ
      field_simp
      ring
    rw [← r,eq,eq,eq]
    linarith [χ_nn b c]
  rcases (add_nonneg b c).eq_or_lt with s|s
  · have xx : x = 0 := by linarith
    have yy : y = 0 := by linarith
    simp [xx,yy,χ]
  have px : 0 < u+x := by positivity
  have py : 0 < u+y := by positivity
  have pz : 0 < u+(x+y)/2 := by positivity
  have eq : (χ u x + χ u y)/2 - χ u ((x+y)/2) =
      u^2*(x-y)^2/((u+x)*(u+y)*(u+(x+y)/2)) := by
    unfold χ
    field_simp
    ring
  rw [← sub_le_iff_le_add',eq]
  unfold χ
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos (mul_pos px py) pz) s]
  have p : u^2 ≤ (u+x)*(u+y) := by nlinarith
  have q : u^2*(x+y) ≤ (u+x)*(u+y)*(2*(u+(x+y)/2)) :=
    mul_le_mul p (by linarith) s.le (mul_nonneg px.le py.le)
  linarith [mul_le_mul_of_nonneg_left q (sq_nonneg (x-y))]

theorem χ_neighbor {u x y : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y) :
    χ u ((x+y)/2) ≤ 4*χ u y + χ x y := by
  obtain ⟨t,_,et⟩ := χ_opt a (show 0 ≤ (x+y)/2 by positivity)
  rw [et]
  have p := χ_sup a c (t/4)
  have q := χ_sup b c (-t/2)
  unfold test at *
  linarith [mul_nonneg (sq_nonneg t) b,mul_nonneg (sq_nonneg t) a]

theorem contract {u x y β : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y)
    (lo : 0 ≤ β) (hi : 2*β ≤ 1) :
    (χ u x + χ ((1-2*β)*u+2*β*x) y)/2 ≤
      (1-β/4)*χ u ((x+y)/2) + 3*χ x y := by
  have m := χ_mix a b c (by linarith) hi
  have g := χ_gap a b c
  have n := mul_le_mul_of_nonneg_left (χ_neighbor a b c) lo
  have cp := mul_le_mul_of_nonneg_right hi (χ_nn b c)
  linarith [χ_nn b c]

theorem contract_corrected {u x y r β : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y)
    (d : 0 ≤ r) (lo : 0 ≤ β) (hi : 2*β ≤ 1) :
    (χ u x + χ ((1-2*β)*u+2*β*x) y)/2 ≤
      (1-β/4)*χ u r + 3*χ x y + 3*|(x+y)/2-r| := by
  have gap := χ_lipschitz a (show 0 ≤ (x+y)/2 by positivity) a d
  rw [sub_self,abs_zero,zero_add] at gap
  linarith [contract a b c lo hi, mul_le_mul_of_nonneg_left gap
    (by linarith : 0 ≤ 1-β/4),mul_nonneg lo (abs_nonneg ((x+y)/2-r))]

theorem dual_scaled {x y w : ℝ} (a : 0 ≤ x) (b : 0 ≤ y)
    (p : 0 < w) (t z : ℝ) :
    2*t*z*(x-y) - w*t^2*(x+y) ≤ z^2/w * χ x y := by
  have key := mul_le_mul_of_nonneg_left (χ_sup a b (t*w/z)) (div_nonneg (sq_nonneg z) p.le)
  by_cases hz : z = 0
  · rw [hz]
    rw [show (0:ℝ)^2 = 0 by norm_num,zero_div,zero_mul,mul_zero,zero_mul,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg p.le (sq_nonneg t)) (add_nonneg a b))
  refine le_trans (le_of_eq ?_) key
  unfold test
  field_simp
  ring

theorem m_difference {u x y ρ β θ : ℝ} (rel : (1+2*β)*ρ = 1) :
    let l := x + (1-θ)*(u-x)
    let r := y + (1-θ)*ρ*((1-2*β)*u+2*β*x-y)
    (l+r)/2 = (1-θ)*ρ*u+(1-(1-θ)*ρ)*((x+y)/2) ∧
    l-r = θ*(x-y)+2*(1-θ)*(1-ρ)*(u-(x+y)/2) := by
  dsimp
  constructor
  · linear_combination ((1-θ)*(x-u)/2)*rel
  · linear_combination ((1-θ)*(u-x))*rel

theorem mix_bound {l r u x y θ b : ℝ} (a : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (tp : 0 < θ)
    (total : θ * (x+y)/2 + θ*(u+(x+y)/2) ≤ l+r)
    (diff : l-r = θ*(x-y) + b*(u-(x+y)/2)) :
    fork l r ≤ 2*θ * χ x y + b^2/θ * χ u ((x+y)/2) := by
  obtain ⟨t,_,et⟩ := χ_opt hl hr
  refine (fork_high hl hr).trans ?_
  rw [et,test,diff]
  have X := dual_scaled hx hy (show 0 < θ/2 by positivity) t θ
  rw [show θ^2/(θ/2) = 2*θ by field_simp; ring] at X
  have Y := dual_scaled a (show 0 ≤ (x+y)/2 by positivity) tp t b
  linarith [mul_le_mul_of_nonneg_left total (sq_nonneg t)]

theorem information {u x y ρ β θ : ℝ} (a : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (rel : (1+2*β)*ρ = 1) (lo : 0 ≤ β) (hi : 2*β ≤ 1)
    (rp : 1/2 ≤ ρ) (rh : ρ ≤ 1) (tp : 0 < θ) (th : θ ≤ 1/4) :
    fork (x+(1-θ)*(u-x)) (y+(1-θ)*ρ*((1-2*β)*u+2*β*x-y)) ≤
      2*θ * χ x y + (16*β^2/θ) * χ u ((x+y)/2) := by
  obtain ⟨sum,diff⟩ := m_difference (x:=x) (y:=y) (u:=u) (θ:=θ) rel
  have rl : 0 ≤ (1-θ)*ρ := mul_nonneg (by linarith) (by linarith)
  have rr : (1-θ)*ρ ≤ 1-θ := mul_le_of_le_one_right (by linarith) rh
  have l0 : 0 ≤ x+(1-θ)*(u-x) := by
    linarith [mul_nonneg (show 0 ≤ 1-θ by linarith) a,mul_nonneg tp.le hx]
  have r0 : 0 ≤ y+(1-θ)*ρ*((1-2*β)*u+2*β*x-y) := by
    have p := add_nonneg (mul_nonneg (sub_nonneg.mpr hi) a) (mul_nonneg (show 0 ≤ 2*β by linarith) hx)
    linarith [mul_nonneg rl p,mul_nonneg (show 0 ≤ 1-(1-θ)*ρ by linarith) hy]
  have avg : 0 ≤ (x+y)/2 := by positivity
  have b0 : 0 ≤ 2*(1-θ)*(1-ρ) := mul_nonneg (by linarith) (by linarith)
  have b1 : 2*(1-θ)*(1-ρ) ≤ 4*β := by
    linarith [mul_nonneg tp.le (sub_nonneg.mpr rh),mul_le_of_le_one_right lo rh]
  refine (mix_bound a hx hy l0 r0 tp ?_ diff).trans ?_
  · have u0 : θ ≤ (1-θ)*ρ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right u0 a,mul_le_mul_of_nonneg_right rr avg,mul_nonneg tp.le a]
  · have q : (2*(1-θ)*(1-ρ))^2 ≤ 16*β^2 := by nlinarith [mul_self_le_mul_self b0 b1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q tp.le)
      (χ_nn a avg))

end
end FlowShop.CurrentPaths