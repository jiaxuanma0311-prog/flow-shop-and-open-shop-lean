import T2.SlotsTable
import T2.SlotsForest

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Forest Endpoints

/-- Only the budget ratio matters for a time partition. -/
def binsCfg : Config := ⟨1/2^25,by norm_num,by norm_num,0,le_rfl,by norm_num⟩

theorem capacity (n : ℕ) : cap binsCfg n = rise^n := by
  rw [cap_power,show 1+2*binsCfg.β=rise by norm_num [binsCfg,rise]]

def cut (P : ℕ) := ⌈(P:ℝ) ^ (1/50:ℝ)⌉₊
def width (P : ℕ) := ⌈(cut P:ℝ) ^ (3/4:ℝ)⌉₊

theorem width_limit (large : 2^200 ≤ P) :
    √(P:ℝ) * ((↑(2^25*(3*width P):ℕ):ℝ)*log (12*P)) ≤ P/4 := by
  let y := (P:ℝ)^(1/8:ℝ)
  have h : (2:ℝ)^200 ≤ P := by exact_mod_cast large
  have up : (1:ℝ) ≤ P := by linarith
  have pos : (0:ℝ) < P := by linarith
  have y1 : 1 ≤ y := Real.one_le_rpow up (by norm_num)
  have y8 : y^8 = (P:ℝ) := by
    rw [show y=(P:ℝ)^(1/8:ℝ) by rfl,←rpow_natCast,←rpow_mul pos.le]
    norm_num
  have y20 : (2:ℝ)^20 ≤ y := by
    by_contra! v
    have q := pow_lt_pow_left₀ v (by linarith) (by decide : (8:ℕ) ≠ 0)
    linarith
  have y4 : √(P:ℝ) = y^4 := by
    rw [←y8,show y^8=(y^4)^2 by ring, Real.sqrt_sq (by positivity)]
  have cutLo : (1:ℝ) ≤ cut P :=
    (one_le_rpow up (by norm_num : (0:ℝ) ≤ 1/50)).trans (Nat.le_ceil _)
  have cutHi : (cut P:ℝ) ≤ y+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (P:ℝ)^(1/50:ℝ))).le.trans
      (add_le_add_right (rpow_le_rpow_of_exponent_le up (by norm_num : (1/50:ℝ) ≤ 1/8)) _)
  have w : (width P:ℝ) ≤ 3*y := by
    have e := rpow_le_rpow_of_exponent_le cutLo (by norm_num : (3/4:ℝ) ≤ 1)
    rw [rpow_one] at e
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (cut P:ℝ)^(3/4:ℝ))).le.trans
    linarith
  have logBound : log (12*P) ≤ 20*y := by
    rw [log_mul (by norm_num) pos.ne']
    have v : log P ≤ y/(1/8:ℝ) := log_le_rpow_div pos.le (by norm_num)
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  have core : (↑(2^25*(3*width P):ℕ):ℝ)*log (12*P) ≤ √(P:ℝ)/4 := by
    rw [y4]
    push_cast
    apply (mul_le_mul_of_nonneg_left logBound
      (show (0:ℝ) ≤ 33554432*(3*width P) by positivity)).trans
    have wy := mul_le_mul_of_nonneg_right w (by linarith : 0 ≤ y)
    have yy := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^20) y20 2) (sq_nonneg y)
    linarith [sq_nonneg y]
  apply (mul_le_mul_of_nonneg_left core (sqrt_nonneg _)).trans_eq
  rw [←mul_div_assoc,mul_self_sqrt pos.le]

#print axioms width_limit

def fine (P : ℕ) : Policy T := finer binsCfg (width P)
def coarse (P : ℕ) : Policy T := slower binsCfg (width P)

/-- Both reveal orders and their overlap are instantiated on the common
padded table. The extra clock states have zero read and table mass. -/
theorem claim3 {K : Type} [Fintype K] [Nonempty K] {D n : ℕ}
    (big : 2^200 ≤ P) (j : ℕ) (idx : K → Fin n) (inj : Function.Injective idx)
    (many : (P:ℝ)/4 ≤ Fintype.card K)
    (p : K → Weights (2^D) T) (q : Weights (2^D) T)
    (nn : ∀ k z, 0 ≤ p k z) (pn : ∀ k, ∑ z, p k z = 1)
    (qn : ∀ z, 0 ≤ q z) (qt : ∑ z, q z = 1)
    (ac : ∀ k z, 0 < p k z → 0 < q z)
    (ratio : ∀ z, q z ≤ 12*P*product 1 z)
    (ζ : K → ℝ) (zp : ∀ k, 0 < ζ k)
    {A C : ℝ}
    (eq18 : ∀ k, Reveal.kl (p k) q ≤ A + 4*(1/256)*(Y (p k) (ζ k) (fine P) j (idx k).val / ζ k))
    (eq17 : ∀ k, Y (p k) (ζ k) (coarse P) j (idx k).val / (2*ζ k) ≤ C) :
    ∃ k, Reveal.kl (p k) q ≤ boundEntropy A C := by
  have pos : (0:ℝ) < P := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2^200) big
  have one : (0:ℝ) < 1 := by norm_num
  have jpos : 0 < 2^D := by positivity
  let f := fun k => order (T:=T) D 1 (fine P) j (idx k).val (fine_nest _ _)
  let g := fun k => order (T:=T) D 1 (coarse P) j (idx k).val (slow_nest _ _)
  apply select_good p q (product 1) (fun k => (f k).tree) (fun k => (g k).tree)
    nn qn (product_pos jpos one) ac pn qt (product_norm jpos one) pos ratio
    (fun k => (f k).complete) (fun k => (g k).complete)
    (fun k => (f k).more (g k) (comparison _ _)) (fun k => (f k).ok)
    (fun k => Y (p k) (ζ k) (fine P) j (idx k).val) ζ eq18
    (fun k => (information _ _ (nn k) (zp k) (f k)).1)
    (fun k => (information _ _ (nn k) (zp k) (g k)).2.trans (eq17 k))
  have extra := ahead (T:=T) binsCfg (b:=25) rfl (width P)
  have avg := average idx inj q qn qt one (by positivity) ratio
    (fine_nest _ _) extra f g
  exact (mul_le_mul_of_nonneg_left avg (sqrt_nonneg _)).trans ((width_limit big).trans many)

#print axioms claim3

end
end FinalT2.Path.Slots

