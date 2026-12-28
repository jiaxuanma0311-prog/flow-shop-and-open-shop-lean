import JointFullPaths
namespace SharpFlow.Advice.Eliminate.Closing
open Real FlowShop
noncomputable section
variable {a h z d L : ℕ} {B H : ℝ} {C : Context a h z B H}

/-- Use the natural logarithm to exhibit an explicit absolute factor. -/
def parameter (m n : ℕ) (p : Grid) : Scale → ℝ
  | .machines => log m
  | .lengths => height p m n
  | .variation => log (SharpFlow.variation p m n + (2:ℝ))

theorem log_envelope {x : ℕ} (pos : 0 < x) :
    (Nat.log 2 x : ℝ)/2 ≤ log x ∧ log x ≤ (Nat.log 2 x : ℝ) + 1 := by
  have lo : (2:ℝ)^Nat.log 2 x ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 pos.ne'
  have hi : (x:ℝ) < 2^(Nat.log 2 x + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have l := log_le_log (by positivity) lo
  have g := log_le_log (by positivity) hi.le
  rw [log_pow] at l g
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [one_div,log_inv] at b
  have u : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · linarith only [l,mul_le_mul_of_nonneg_left (by linarith only [b] : (1:ℝ)/2 ≤ log 2)
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x))]
  · apply g.trans
    push_cast
    exact mul_le_of_le_one_right (by positivity) u

theorem sandwich (j : Scale) (m n : ℕ) (p : Grid) (hm : 0 < m) :
    (j.eval m n p:ℝ)/2 ≤ parameter m n p j ∧
      parameter m n p j ≤ (j.eval m n p:ℝ)+1 := by
  cases j with
  | machines => exact log_envelope hm
  | lengths =>
    simp only [parameter,Scale.eval]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (height p m n)]
  | variation =>
    simpa only [parameter,Scale.eval,Nat.cast_add,Nat.cast_ofNat] using
      log_envelope (x:=SharpFlow.variation p m n+2) (by omega)

def Feasible (A : Algorithm) :=
  ∀ m n p, 2 ≤ n → n ≤ m → Restricted p m n →
    RealTimes.Rectangular p (A.start m n p) m n (A.time m n p)

def Counterexample (A : Algorithm) (j : Scale) (N : ℕ) (c : ℝ) :=
  ∃ m n p, 2 ≤ n ∧ n ≤ m ∧ Restricted p m n ∧
    (N:ℝ) ≤ parameter m n p j ∧
    ∃ s t, RealTimes.Rectangular p s m n t ∧ 0 < t ∧
      c * parameter m n p j * t < A.time m n p

theorem bad_input {A : Algorithm} {j : Scale} {N D : ℕ} (good : Feasible A)
    (dp : 0 < D) (bad : ¬ Guarantees A j (2*N) 1 D) :
    Counterexample A j N (1/(D:ℝ)) := by
  unfold Guarantees at bad
  push_neg at bad
  obtain ⟨m,n,p,hn,hm,big,lim,fail⟩ := bad
  obtain ⟨s,t,fit,gt⟩ := fail (good m n p hn hm lim)
  have im : 0 < m := by omega
  have jn : 0 < n := by omega
  have tp : 0 < t := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (fit.nonneg 0 0 im jn)
      (Nat.cast_pos.mpr ((lim 0 im).2 0 jn).1)) (fit.cap 0 0 im jn)
  obtain ⟨lo,hi⟩ := sandwich j m n p im
  refine ⟨m,n,p,hn,hm,lim,?_,s,t,fit,tp,?_⟩
  · have c : 2*(N:ℝ) ≤ j.eval m n p := by exact_mod_cast big
    linarith only [lo,c]
  rw [one_div, mul_assoc,inv_mul_lt_iff₀ (by positivity : (0:ℝ) < D)]
  simp only [one_mul, Nat.cast_add, Nat.cast_one] at gt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi tp.le) gt
end
end SharpFlow.Advice.Eliminate.Closing
