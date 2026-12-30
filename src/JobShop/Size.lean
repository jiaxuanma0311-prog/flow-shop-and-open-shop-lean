import JobShop.SizeCore
import JobShop.AsymptTags
import JobShop.No

/-! Bounds for the parameters used by the actual common-route construction. -/
namespace JS.Size
open JS.Asympt JS.Route
open scoped Classical
noncomputable section

/-- Rounding the constants up is only for bounding the size. -/
def factor (m P c : ℕ) (η Q S : ℝ) : ℕ :=
  m + P + c + ⌈2 * (P:ℝ) / η + 1⌉₊ + ⌈Q⌉₊ + ⌈S⌉₊

def coeff (m P c : ℕ) (η Q S : ℝ) (r : ℕ) : ℝ :=
  let J := factor m P c η Q S
  ((J+1)*(2*J+9)*r : ℕ)

lemma coeff_nonneg (m P c : ℕ) (η Q S : ℝ) (r : ℕ) :
    0 ≤ coeff m P c η Q S r := by unfold coeff; positivity

variable {M T D q K m B R g p k c P : ℕ} {η Q S A : ℝ}

lemma alphabet_bound (hM : 2 ≤ M) (hg : 0 < g) (hη : 0 < η)
    (hp : p*g ≤ P*M) :
    ⌈2*(p:ℝ)/η⌉₊ ≤ ⌈2*(P:ℝ)/η+1⌉₊ * M := by
  have hp' : (p:ℝ) ≤ (P:ℝ)*M := by
    exact_mod_cast (le_trans (by nlinarith : p ≤ p*g) hp)
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  calc
    _ ≤ 2*((P:ℝ)*M)/η := by
      exact div_le_div_of_nonneg_right (by linarith) hη.le
    _ ≤ (2*(P:ℝ)/η+1) * M := by
      rw [add_mul, div_mul_eq_mul_div, ← mul_assoc]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

/-- A fixed power covers polynomial dependence on all five arguments. -/
theorem bound (m r : ℕ) (hM : 2 ≤ M) (hg : 0 < g) (hgM : g ≤ M) (hη : 0 < η)
    (hp : p*g ≤ P*M) (hq : (q:ℝ) ≤ Q * ((M:ℝ)/g)) (hr : (R:ℝ) ≤ S*g)
    (hB : B = ⌈2*(p:ℝ)/η⌉₊) (hD : D = B^p) (hk : k ≤ q) (hK : K ≤ c^k) :
    (pool M (target D (m*g) g q R) D q K : ℝ)^r ≤
      (2:ℝ)^(coeff m P c η Q S r * ((M:ℝ)/g * Real.logb 2 M)) := by
  let J := factor m P c η Q S
  have hP : P ≤ J := by unfold J factor; omega
  have hQ : Q ≤ (J:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by unfold J factor; omega))
  have hS : S ≤ (J:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by unfold J factor; omega))
  have hp' := hp.trans (Nat.mul_le_mul_right _ hP)
  have hq' : q*g ≤ J*M := by
    have ha := hq.trans (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (M:ℝ)/g))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (g:ℝ))] at ha
    exact_mod_cast ha
  have hr' : R ≤ J*M := by
    have ha := hr.trans (mul_le_mul hS (Nat.cast_le.mpr hgM) (by positivity) (by positivity))
    exact_mod_cast ha
  have hB' : B ≤ J*M := by
    rw [hB]
    exact (alphabet_bound hM hg hη hp).trans
      (Nat.mul_le_mul_right _ (by unfold J factor; omega))
  have hpool := pool_bound hM hgM hq' hg (by unfold J factor; omega : m ≤ J) hB' hr'
    hD (show target D (m*g) g q R = _ from rfl) (by unfold J factor; omega : c ≤ J) hk hK
  have he : ((J+1)*(p+q+9))*g ≤ ((J+1)*(2*J+9))*M := by
    rw [mul_assoc, mul_assoc]
    apply Nat.mul_le_mul_left
    linarith
  exact scale_bound hM hg hpool he r

/-- Use A = 4m/η. No lower bound on M in terms of the PCP input size is needed. -/
theorem grid_bound {d : ℕ} (m r : ℕ) (hM : 2 ≤ M) (hd : 0 < d) (hg : 0 < g)
    (h : g^(12*d) ≤ M) (hη : 0 < η) (hA : 1 ≤ A)
    (hp : p*g ≤ P*M) (hB : B = ⌈2*(p:ℝ)/η⌉₊) (hD : D = B^p)
    (hR : R = nextPower ⌈A*g⌉₊) (hq : q = R * depth M g) (hK : K ≤ c^depth M g) :
    (pool M (target D (m*g) g q R) D q K : ℝ)^r ≤
      (2:ℝ)^(coeff m P c η (4*A) (2*A) r * ((M:ℝ)/g * Real.logb 2 M)) := by
  have hgM := (Nat.le_self_pow (by omega : 12*d ≠ 0) _).trans h
  have hr : (R:ℝ) ≤ 2*A*g := by
    rw [hR, mul_assoc]
    exact (power_upper (one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hg))).le
  have hq' : (q:ℝ) ≤ 4*A*((M:ℝ)/g) := by
    rw [hq, hR]
    exact q_bound hd hg h hA
  have hk : depth M g ≤ q := by
    have hR1 : 0 < R := by rw [hR,nextPower]; positivity
    rw [hq]
    exact Nat.le_mul_of_pos_left _ hR1
  exact bound m r hM hg hgM hη hp hq' hr hB hD hk hK

/-- Directly accepts the query counts returned by Assign.setup. -/
theorem actual {d L : ℕ} [NeZero g] (queries : ZMod g × ZMod g → Type)
    [∀ s, Fintype (queries s)] (m r : ℕ)
    (hM : 2 ≤ M) (hd : 0 < d) (h : g^(12*d) ≤ M) (hη : 0 < η) (hA : 1 ≤ A)
    (hp : p*g ≤ P*M) (hB : B = ⌈2*(p:ℝ)/η⌉₊) (hD : D = B^p)
    (hR : R = nextPower ⌈A*g⌉₊) (hq : q = R * depth M g)
    (hL : ∀ s, Fintype.card (queries s) * g^2 ≤ L*M) :
    (pool M (target D (m*g) g q R) D q (Fintype.card (Tag m g queries)) : ℝ)^r ≤
      (2:ℝ)^(coeff m P (tagBase m L) η (4*A) (2*A) r * ((M:ℝ)/g * Real.logb 2 M)) :=
  grid_bound m r hM hd (NeZero.pos g) h hη hA hp hB hD hR hq (tag_count queries m hd h hL)

/-- Numerical composition of a size estimate with the PCP exponent. -/
theorem after_pcp {d l : ℕ} {X C N b : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hN : 4 ≤ N)
    (hpcp : (M:ℝ) ≤ C * N * Real.logb 2 N ^ l) (m : ℕ)
    (hg : g = gridSize m d M) (hb : 0 ≤ b)
    (hx : X ≤ (2:ℝ)^(b * ((M:ℝ)/g * Real.logb 2 M))) :
    X ≤ (2:ℝ)^((b * capTwo C (1+m.factorial) d l) * N ^ (1 - 1/(24*(d:ℝ)))) := by
  rw [hg] at hx
  apply hx.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [mul_assoc b]
  exact mul_le_mul_of_nonneg_left (budget hd hM hN hpcp m) hb

end
end JS.Size
