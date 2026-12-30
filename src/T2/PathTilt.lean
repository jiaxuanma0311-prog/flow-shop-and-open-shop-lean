import BinaryTree

namespace FinalT2.Path
open FlowShop.ResetKernel FlowShop.CurrentPaths FlowShop.CallFlows Finset Real
noncomputable section

variable {Ω : Type} {T : ℕ} {w : Ω → ℝ} {y : Ω → Fin (T+2)}
  {η ε : ℝ} {t : Fin (T+2)}

def tilted (w : Ω → ℝ) (y : Ω → Fin (T+2)) (η : ℝ) (z : Ω × Bool) :=
  weight w y (1/2) z * (if z.2 then 1-η else 1+η)

def preExit (y : Ω → Fin (T+2)) (z : Ω × Bool) := y z.1

theorem tilt_total (hw : ∀ x, 0 ≤ w x) (one : HasSum w 1) (η : ℝ) :
    HasSum (tilted w y η) 1 := by
  have q := (keep_branch (y:=y) hw one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1+η)
  have r := (reset_branch (y:=y) hw one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1-η)
  rw [show (1:ℝ) = (1-1/2)*(1+η) + (1/2)*(1-η) by ring]
  exact join_branches q r

theorem tilt_ratio (hw : ∀ x, 0 ≤ w x) (one : HasSum w 1) (lo : 0 ≤ η)
    (z : Ω × Bool) :
    (1-η)*weight w y (1/2) z ≤ tilted w y η z ∧
      tilted w y η z ≤ (1+η)*weight w y (1/2) z := by
  have h := nonneg (y:=y) hw one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) z
  unfold tilted
  split <;> constructor <;> nlinarith

theorem tilt_nonneg (hw : ∀ x, 0 ≤ w x) (one : HasSum w 1) (lo : 0 ≤ η) (hi : η ≤ 1)
    (z : Ω × Bool) : 0 ≤ tilted w y η z :=
  (mul_nonneg (sub_nonneg.mpr hi)
    (nonneg hw one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) z)).trans (tilt_ratio hw one lo z).1

def contract (η p : ℝ) := p - η * min p (1-p)

theorem tilt_tail (hw : ∀ x, 0 ≤ w x) (one : HasSum w 1) (η : ℝ) (u : ℕ) :
    1 - cdf (tilted w y η) (preExit y) u = contract η (1 - cdf w y u) := by
  have h := keep_prefix (y:=y) hw one (1/2) u
  have k : HasSum (fun z => if (y z).val < u then weight w y (1/2) (z,false) else 0)
      (min (cdf w y u) (1/2)) := by
    unfold kept at h
    rw [sum_range_sub (fun i => min (cdf w y i) (1-1/2)), cdf_zero] at h
    norm_num at h
    exact h
  have l : HasSum (fun z => if (y z).val < u then weight w y (1/2) (z,true) else 0)
      (cdf w y u - min (cdf w y u) (1/2)) := by
    refine ((cdf_hasSum hw one u).sub k).congr_fun ?_
    intro z
    split
    · rw [← pair_weight w y (1/2) z,add_sub_cancel_left]
    · ring
  have b : HasSum (fun z => if (preExit y z).val < u then tilted w y η z else 0)
      (min (cdf w y u) (1/2)*(1+η) + (cdf w y u - min (cdf w y u) (1/2))*(1-η)) := by
    apply join_branches
    · refine (k.mul_right (1+η)).congr_fun ?_
      intro z
      simp only [preExit,tilted,Bool.false_eq_true,↓reduceIte]
      split <;> ring
    · refine (l.mul_right (1-η)).congr_fun ?_
      intro z
      simp only [preExit,tilted,↓reduceIte]
      split <;> ring
  rw [cdf,b.tsum_eq,contract]
  rcases le_total (cdf w y u) (1/2) with a|a
  · rw [min_eq_left a,min_eq_right (by linarith)]
    ring
  · rw [min_eq_right a,min_eq_left (by linarith)]
    ring

theorem contract_mono (lo : 0 ≤ η) (hi : η ≤ 1) : Monotone (contract η) := by
  intro p q pq
  unfold contract
  have h : min q (1-q) ≤ q-p + min p (1-p) := by
    rcases le_total p (1-p) with a|a
    · rw [min_eq_left a]
      linarith [min_le_left q (1-q)]
    · rw [min_eq_right a]
      linarith [min_le_right q (1-q)]
  nlinarith [mul_le_mul_of_nonneg_left h lo, mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr pq)]

theorem tilt_reset_domination (hw : ∀ x, 0 ≤ w x) (one : HasSum w 1)
    (lo : 0 ≤ η) (hi : η ≤ 1) (el : 0 ≤ ε) (eu : ε ≤ 1)
    (ge : ∀ x, t ≤ y x) {u : ℕ} (cut : t.val < u)
    {p q δ r : ℝ} (dom : 1-cdf w y u ≤ p) (p₀ : 0 ≤ p) (p₁ : p ≤ 1)
    (q₀ : 0 ≤ q) (de : δ ≤ η) (re : r ≤ ε)
    (err : p - δ*min p (1-p) - r ≤ q) :
    1 - cdf (weight (tilted w y η) (preExit y) ε) (output t (preExit y)) u ≤ q := by
  rw [marked_tail (tilted w y η) (preExit y) (tilt_nonneg hw one lo hi) (tilt_total hw one η) el eu
     (fun z => ge z.1) cut,tilt_tail hw one]
  apply max_le q₀
  have h := contract_mono lo hi dom
  have m := mul_le_mul_of_nonneg_right de (le_min p₀ (sub_nonneg.mpr p₁))
  unfold contract at *
  linarith

theorem root_tail {p : ℝ} {n : ℕ} (_h₀ : 0 < p) (h₁ : p ≤ 1) (h : 2 ≤ n*p) :
    (1-p)^n < 1/4 := by
  have a : 1-p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr h₁) a n).trans_lt ?_
  rw [←exp_nat_mul,mul_neg,exp_neg,←one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr h)
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith [add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]

theorem success_from_labels {α : Type} (a : α → ℝ) (f : α → ℝ) (over : α → Prop)
    [DecidablePred over] {generated success tail : ℝ}
    (nn : ∀ i, 0 ≤ a i) (one : HasSum a 1)
    (gen : 3/4 ≤ generated) (surv : HasSum (fun i => a i*f i) success)
    (err : HasSum (fun i => if over i then a i else 0) tail)
    (dom : ∀ i, ¬over i → generated ≤ f i) (nonneg : ∀ i, 0 ≤ f i)
    (small : tail ≤ 1/4) : 1/2 ≤ success := by
  have bound : (3/4)*1 ≤ success + tail := by
    refine hasSum_le ?_ (one.mul_left (3/4)) (surv.add err)
    intro i
    split
    · nlinarith [mul_nonneg (nn i) (nonneg i),nn i]
    · rename_i no
      nlinarith [mul_le_mul_of_nonneg_left (gen.trans (dom i no)) (nn i)]
  linarith

#print axioms tilt_reset_domination
#print axioms root_tail
#print axioms success_from_labels

end
end FinalT2.Path

