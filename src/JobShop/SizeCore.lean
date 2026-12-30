import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One size bound for enumeration and explicit unary output.
M is the number of remaining clauses, T the nominal makespan, D the number
of candidates, q the permutation length and K the number of distinct tags. -/
namespace JS.Size
variable {M T D q K m B R g p k c J : ℕ}

def pool (M T D q K : ℕ) := 1 + M + T + D + q.factorial + K

theorem covers (M T D q K : ℕ) :
    1 ≤ pool M T D q K ∧ M ≤ pool M T D q K ∧ T ≤ pool M T D q K ∧
    D ≤ pool M T D q K ∧ q.factorial ≤ pool M T D q K ∧ K ≤ pool M T D q K := by
  unfold pool
  omega

lemma linear_base (hM : 2 ≤ M) (J : ℕ) : J*M ≤ M^(J+1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (show 1 < M by omega)).le

lemma pool_bound (hM : 2 ≤ M) (hgM : g ≤ M)
    (hq : q*g ≤ J*M) (hg : 0 < g)
    (hm : m ≤ J) (hB : B ≤ J*M) (hR : R ≤ J*M)
    (hD : D = B^p) (hT : T = D*(m*g)*g^2*(q*R^(q+1)))
    (hc : c ≤ J) (hk : k ≤ q) (hK : K ≤ c^k) :
    pool M T D q K ≤ M^((J+1)*(p+q+9)) := by
  let U := M^(J+1)
  have hMU : M ≤ U := Nat.le_self_pow (by omega) _
  have hU : 2 ≤ U := hM.trans hMU
  have hu : 0 < U := by omega
  have hJU : J*M ≤ U := linear_base hM J
  have hJ : J ≤ U := le_trans (by nlinarith) hJU
  have hqU : q ≤ U := le_trans (by nlinarith : q ≤ q*g) (hq.trans hJU)
  have hgU := hgM.trans hMU
  let W := U^(p+q+6)
  have huW : U ≤ W := Nat.le_self_pow (by omega) _
  have hDU : D ≤ U^p := hD.le.trans (Nat.pow_le_pow_left (hB.trans hJU) _)
  have hqW : U^q ≤ W := Nat.pow_le_pow_right hu (by omega : q ≤ p+q+6)
  have hDW : D ≤ W := hDU.trans (Nat.pow_le_pow_right hu (by omega : p ≤ p+q+6))
  have hKW : K ≤ W := hK.trans ((Nat.pow_le_pow_left (hc.trans hJ) _).trans
    ((Nat.pow_le_pow_right hu hk).trans hqW))
  have hfact : q.factorial ≤ W :=
    (Nat.factorial_le_pow q).trans ((Nat.pow_le_pow_left hqU q).trans hqW)
  have hTW : T ≤ W := by
    rw [hT]
    calc
      _ ≤ U^p * (U*U) * U^2 * (U * U^(q+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hDU (Nat.mul_le_mul (hm.trans hJ) hgU))
          (Nat.pow_le_pow_left hgU 2))
          (Nat.mul_le_mul hqU (Nat.pow_le_pow_left (hR.trans hJU) _))
      _ = _ := by unfold W; ring
  calc
    _ ≤ 6*W := by unfold pool; omega
    _ ≤ U^3 * W := Nat.mul_le_mul_right _ (by
      exact le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left hU 3))
    _ = M^((J+1)*(p+q+9)) := by
      unfold W U
      rw [← pow_add, ← pow_mul]
      congr 2
      omega

lemma scale_bound {X I : ℕ} (hM : 2 ≤ M) (hg : 0 < g)
    (hx : X ≤ M^I) (hI : I*g ≤ J*M) (r : ℕ) :
    (X:ℝ)^r ≤ (2:ℝ)^(((J*r:ℕ):ℝ)*((M:ℝ)/g * Real.logb 2 M)) := by
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hI' : (I:ℝ) ≤ (J:ℝ)*((M:ℝ)/g) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (g:ℝ))]
    exact_mod_cast hI
  have hpos : 0 < (M:ℝ) := by linarith
  calc
    _ ≤ ((M:ℝ)^I)^r := by exact_mod_cast Nat.pow_le_pow_left hx r
    _ = (2:ℝ) ^ (Real.logb 2 M * ((I:ℝ)*r)) := by
      rw [← Nat.cast_mul, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hpos, pow_mul]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      rw [Nat.cast_mul]
      have hlog := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hM1
      linarith only [mul_le_mul_of_nonneg_right hI'
        (mul_nonneg hlog (Nat.cast_nonneg (α:=ℝ) r))]

end JS.Size
