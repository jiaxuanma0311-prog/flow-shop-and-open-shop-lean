import OuterWalk
import Mathlib.Analysis.SpecialFunctions.Exp
namespace SharpFlow.Inner
open FlowShop.Walk Real Finset
noncomputable section
variable {X Z : Type} [Fintype X] [Fintype Z]
def pair (a b : X → Bool) := (density a + density b)/2+1/32
def rate : ℝ := 19/20

theorem pair_pos (a b : X → Bool) : 0 ≤ pair a b := by
  unfold pair
  linarith [density_nonneg a,density_nonneg b]

theorem means (a b : X → Bool) : √(density a)*√(density b) ≤ pair a b := by
  have p := Real.sq_sqrt (density_nonneg a)
  have q := Real.sq_sqrt (density_nonneg b)
  unfold pair
  nlinarith [sq_nonneg (√(density a)-√(density b))]

theorem advance {T : (X → ℝ) → X → ℝ} (h : Mixing T (1/32)) (a b : X → Bool)
    {g : X → ℝ} (s : Supported b g) :
    l2 (mask a (T g)) ≤ pair a b*l2 g := by
  let f := mask a (T g)
  have eq : (fun x => (f x)^2) = (fun x => f x * T g x) := by
    funext x
    cases h : a x <;> simp [f,mask,h,pow_two]
  have hmean : avg f * avg g ≤ ((density a+density b)/2) * l2 f * l2 g := by
    have le : √(density a)*√(density b) ≤ (density a+density b)/2 := by
      nlinarith [Real.sq_sqrt (density_nonneg a),Real.sq_sqrt (density_nonneg b),
        sq_nonneg (√(density a)-√(density b))]
    calc
      _ ≤ |avg f| * |avg g| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (√(density a)*l2 f)*(√(density b)*l2 g) :=
        mul_le_mul (supported_avg (masked a (T g)) le_rfl) (supported_avg s le_rfl)
          (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (nn f))
      _ = (√(density a)*√(density b))*l2 f*l2 g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (nn f)) (nn g)
  have cmp : l2 f * l2 f ≤ l2 f * (pair a b*l2 g) := by
    rw [← pow_two,square,eq]
    unfold pair
    linarith only [hmean,(abs_le.mp (h f g)).2]
  rcases (nn f).eq_or_lt with he | hp
  · exact he.ge.trans (mul_nonneg (pair_pos _ _) (nn g))
  · exact le_of_mul_le_mul_left cmp hp

def slope (x : ℝ) := x/rate-1
theorem tangent (x : ℝ) : x ≤ rate * exp (slope x) := by
  have := Real.add_one_le_exp (slope x)
  unfold slope rate at *
  linarith

def budget (A : ℕ → X → Bool) (t i : ℕ) :=
  (∑ j ∈ range (t+1), density (A (i+j))) -
    (density (A i)+density (A (i+t)))/2 + t/32

theorem walk_estimate {T : (X → ℝ) → X → ℝ} (h : Mixing T (1/32)) (A : ℕ → X → Bool)
    (t i : ℕ) : l2 (walk T A t i) ≤ rate^t * exp (budget A t i/rate-t) *
        √(density (A (i+t))) := by
  induction t generalizing i with
  | zero => simp [walk,indicator_l2,budget,show ∀ d : ℝ, (d+d)/2=d by intro; ring]
  | succ t ih =>
    have eq : budget A (t+1) i/rate-↑(t+1:ℕ) =
        slope (pair (A i) (A (i+1))) + (budget A t (i+1)/rate-t) := by
      unfold budget slope pair
      rw [sum_range_succ' (n:=t+1)]
      have re : (∑ j ∈ range (t+1), density (A (i+(j+1)))) =
          ∑ j ∈ range (t+1), density (A (i+1+j)) :=
        sum_congr rfl (fun j _ => by rw [show i+(j+1)=i+1+j by omega])
      rw [re, Nat.add_zero, show i+(t+1)=i+1+t by omega]
      push_cast
      ring
    rw [walk]
    apply (advance h _ _ (walk_support T A t (i+1))).trans
    apply (mul_le_mul (tangent _) (ih (i+1)) (nn _)
      (mul_nonneg (by unfold rate; norm_num) (Real.exp_pos _).le)).trans
    rw [eq,Real.exp_add,pow_succ,show i+(t+1)=i+1+t by omega]
    exact le_of_eq (by ring)

/-- Pair consecutive target densities, including the last with the
    first. This uses only the bilinear mixing estimate. -/
theorem average_bound (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : ℕ → X → Bool) (t : ℕ)
    (small : ∑ j ∈ range (t+1), density (A j) ≤ (9/10:ℝ)*(t+1)) :
    density (allHits step A t) ≤ (19/20:ℝ)^(t+1) := by
  rw [density,avg_prod]
  change avg (fun x => avg (indicator (hits step A t 0 x))) ≤ _
  simp_rw [conditional]
  let a := A 0
  let b := A (0+t)
  let y := budget A t 0/rate-t
  have ey : slope (pair a b) + y ≤ 0 := by
    unfold a b y slope pair budget rate
    simp only [zero_add]
    linarith [Nat.cast_nonneg (α:=ℝ) t]
  have pos : 0 < rate := by unfold rate; norm_num
  calc
    _ ≤ |avg (walk (transition step) A t 0)| := le_abs_self _
    _ ≤ √(density a)*l2 (walk (transition step) A t 0) :=
      supported_avg (walk_support _ _ _ _) le_rfl
    _ ≤ √(density a)*(rate^t*exp y*√(density b)) :=
      mul_le_mul_of_nonneg_left (walk_estimate mix A t 0) (Real.sqrt_nonneg _)
    _ = (√(density a)*√(density b))*(rate^t*exp y) := by ring
    _ ≤ (rate*exp (slope (pair a b)))*(rate^t*exp y) :=
      mul_le_mul_of_nonneg_right ((means _ _).trans (tangent _)) (by positivity)
    _ = rate^(t+1)*exp (slope (pair a b)+y) := by rw [exp_add]; ring
    _ ≤ rate^(t+1) := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ey)
end
end SharpFlow.Inner
