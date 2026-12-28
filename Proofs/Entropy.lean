import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic potential in the proof of Lemma 6. -/
namespace FlowShop.Entropy

open Real Finset

noncomputable def h (x : ℝ) := x * log x

/-- A supporting line to x log x at an arbitrary positive point.
At zero this uses the convention 0 log 0 = 0. -/
theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y + x - y ≤ h x := by
  unfold h
  rcases hx.eq_or_lt with e | pos
  · subst x; simp; linarith
  have bound := Real.log_le_sub_one_of_pos (div_pos hy pos)
  rw [Real.log_div hy.ne' pos.ne'] at bound
  have hh := mul_le_mul_of_nonneg_left bound pos.le
  rw [mul_sub x (y / x), mul_div_cancel₀ _ pos.ne'] at hh
  nlinarith

/-- The child correction term before summing over the children. -/
theorem weighted_tangent {b c y z : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hy : 0 < y) (hz : 0 < z) :
    b * (log y - log z) ≤ h b - b * log c - b + c * y / z := by
  have H := tangent hb (div_pos (mul_pos hc hy) hz)
  rw [Real.log_div (mul_pos hc hy).ne' hz.ne', Real.log_mul hc.ne' hy.ne'] at H
  linarith

variable {I : Type} [Fintype I]

theorem sum_div (f : I → ℝ) (z : ℝ) :
    (∑ i, f i) / z = ∑ i, f i / z := by
  simp only [div_eq_mul_inv, sum_mul]

theorem log_average (y : I → ℝ) {z : ℝ}
    (hy : ∀ i, 0 < y i) (hz : 0 < z)
    (mean : ∑ i, y i = (Fintype.card I : ℝ) * z) :
    ∑ i, log (y i) ≤ (Fintype.card I : ℝ) * log z := by
  have step : ∀ i, log (y i) ≤ y i / z - 1 + log z := by
    intro i
    have H := Real.log_le_sub_one_of_pos (div_pos (hy i) hz)
    rw [Real.log_div (hy i).ne' hz.ne'] at H
    linarith
  refine le_trans (sum_le_sum (s:=univ) (fun i _ => step i)) ?_
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,mean,mul_div_cancel_right₀ _ hz.ne']
  simp

/-- b is the departure flow of the preceding sibling. Its ordering
inside the finite sum may be any permutation of the children. -/
theorem average_entropy (b y : I → ℝ) {c z : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hy : ∀ i, 0 < y i) (hc : 0 ≤ c) (hz : 0 < z)
    (bc : ∑ i, b i = (Fintype.card I : ℝ)*c)
    (yz : ∑ i, y i = (Fintype.card I : ℝ)*z) :
    ∑ i, b i * (log (y i) - log z) ≤
      ∑ i, h (b i) - (Fintype.card I : ℝ)*h c := by
  rcases hc.eq_or_lt with eq | pos
  · subst c
    have zero : ∀ i, b i = 0 := by
      have all := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=b)
        (fun i _ => hb i)).mp (by simpa using bc)
      exact fun i => all i (mem_univ i)
    simp [zero,h]
  refine le_trans (sum_le_sum (s:=univ)
    (fun i _ => weighted_tangent (hb i) pos (hy i) hz)) ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_div,
    ← mul_sum,bc,yz,← mul_assoc c,mul_div_cancel_right₀ _ hz.ne']
  unfold h
  exact le_of_eq (by ring)

/-- Pointwise cancellation in the child potential. The cyclic shift
only has to preserve the sum of h over the child flows. -/
theorem child_bound (a b prev y : I → ℝ) {c z A l : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (ha : 0 ≤ A)
    (hp : ∀ i, 0 ≤ prev i) (hy : ∀ i, 0 < y i) (hc : 0 ≤ c) (hz : 0 < z)
    (bc : ∑ i, prev i = (Fintype.card I : ℝ)*c)
    (yz : ∑ i, y i = (Fintype.card I : ℝ)*z)
    (shift : ∑ i, h (prev i) = ∑ i, h (b i))
    (flow : ∀ i, a i = (1-l)*A + l*prev i) :
    ∑ i, (a i * log (y i) - l*h (b i)) ≤
      (Fintype.card I : ℝ) * ((1-l)*A*log z + l*c*log z - l*h c) := by
  have t := average_entropy prev y hp hy hc hz bc yz
  simp_rw [mul_sub] at t
  rw [sum_sub_distrib,← sum_mul,bc,shift] at t
  have t1 := mul_le_mul_of_nonneg_left t hl
  have t2 := mul_le_mul_of_nonneg_left (log_average y hy hz yz)
    (mul_nonneg (sub_nonneg.mpr hl') ha)
  simp_rw [flow,add_mul,mul_assoc l (prev _)]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  linarith

/-- Entropy bound using only an upper bound on the support size. -/
theorem support (b : I → ℝ) (s : Finset I) {M : ℝ} (hm : 0 < M)
    (card : (s.card : ℝ) ≤ M) (hb : ∀ i, 0 ≤ b i)
    (off : ∀ i, i ∉ s → b i = 0) (mass : ∑ i, b i = 1) :
    -(∑ i, h (b i)) ≤ log M := by
  have sub : ∑ i ∈ s, b i = 1 := by
    rw [← mass]
    exact sum_subset (subset_univ s) (fun i _ hi => off i hi)
  have eq : ∑ i ∈ s, h (b i) = ∑ i, h (b i) :=
    sum_subset (subset_univ s) (fun i _ hi => by simp [off i hi,h])
  have t := sum_le_sum (s:=s) fun i _ => tangent (hb i) (inv_pos.mpr hm)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,sub,eq,Real.log_inv,
    sum_const,nsmul_eq_mul] at t
  have lim : (s.card : ℝ)*M⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hm).mpr card
  linarith

theorem one_sided {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    h y - h x ≤ y - x := by
  rcases (hx.trans hxy).eq_or_lt with eq | pos
  · have same : x = y := by linarith
    simp only [same, sub_self, le_refl]
  have t := tangent hx pos
  have l := mul_le_mul_of_nonneg_left (Real.log_nonpos pos.le hy) (sub_nonneg.mpr hxy)
  unfold h at *
  linarith

theorem superadditive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    h x + h y ≤ h (x+y) := by
  rcases hx.eq_or_lt with eq | px
  · subst x; simp [h]
  rcases hy.eq_or_lt with eq | py
  · subst y; simp [h]
  unfold h
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log px (le_add_of_nonneg_right hy)) hx)
    (mul_le_mul_of_nonneg_left (Real.log_le_log py (le_add_of_nonneg_left hx)) hy)

/-- Uniform supporting line for the modulus of continuity, at scale u. -/
theorem modulus {x y u : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (le : x ≤ y)
    (hu : 0 < u) (small : u ≤ 1) : |h x - h y| ≤ -(log u) * (y-x) + u := by
  have inc := one_sided hx le hy
  have add := superadditive hx (sub_nonneg.mpr le)
  rw [show x + (y-x) = y by ring] at add
  have tan := tangent (sub_nonneg.mpr le) hu
  have up := mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hu.le small) (sub_nonneg.mpr le)
  have sub : h y - h x ≤ -(log u)*(y-x) + u := by
    have t : y-x ≤ -(log u)*(y-x) + u := by
      by_cases hle : y-x ≤ u
      · linarith
      · have val := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hu)
          (sub_nonneg.mpr le)
        nlinarith
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- For N=T+2 slots and total variation δ=2ε the entropy loss is
δ(1+log(N/δ)). No pointwise positive lower bound on either flow is used. -/
theorem entropy_l1 (b c : I → ℝ) {δ : ℝ}
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (pos : 0 < δ) (size : δ ≤ (Fintype.card I : ℝ))
    (dist : ∑ i, |b i - c i| ≤ δ) :
    |(∑ i, h (b i)) - (∑ i, h (c i))| ≤ δ*(1 + log ((Fintype.card I : ℝ) / δ)) := by
  let n := (Fintype.card I : ℝ)
  let u := δ/n
  have hn : 0 < n := pos.trans_le size
  have hu : 0 < u := div_pos pos hn
  have small : u ≤ 1 := (div_le_one hn).mpr size
  have step : ∀ i, |h (b i)-h (c i)| ≤ -(log u)*|b i-c i| + u := by
    intro i
    rcases le_total (b i) (c i) with bc | cb
    · rw [abs_sub_comm (b i),abs_of_nonneg (sub_nonneg.mpr bc)]
      exact modulus (hb i).1 (hc i).2 bc hu small
    · rw [abs_sub_comm (h (b i)),abs_of_nonneg (sub_nonneg.mpr cb)]
      exact modulus (hc i).1 (hb i).2 cb hu small
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans
    (sum_le_sum (s:=univ) (fun i _ => step i)) ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have up := mul_le_mul_of_nonneg_left dist (neg_nonneg.mpr (Real.log_nonpos hu.le small))
  have l : log (n / δ) = -log u := by rw [← Real.log_inv]; simp [u]
  have scale : n*u = δ := mul_div_cancel₀ _ hn.ne'
  change -log u * (∑ i, |b i-c i|) + n*u ≤ δ*(1+log (n / δ))
  rw [l,scale]
  linarith

end FlowShop.Entropy
