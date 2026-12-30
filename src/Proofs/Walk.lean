import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The short-walk estimate in Section 3.1.  The recurrence counts
transitions, so t transitions correspond to t+1 tested positions. -/
namespace FlowShop.Walk
open Real
noncomputable section

variable {X : Type} [Fintype X]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / (Fintype.card X : ℝ)
def l2 (f : X → ℝ) := Real.sqrt (avg (fun x => (f x)^2))
def Mixing (T : (X → ℝ) → X → ℝ) (η : ℝ) : Prop :=
  ∀ f g : X → ℝ, |avg (fun x => f x * T g x) - avg f * avg g| ≤ η * l2 f * l2 g

def indicator (a : X → Bool) (x : X) : ℝ := if a x then 1 else 0
def density (a : X → Bool) := avg (indicator a)
def mask (a : X → Bool) (f : X → ℝ) (x : X) := if a x then f x else 0
def Supported (a : X → Bool) (f : X → ℝ) := ∀ x, a x = false → f x = 0

theorem nn (f : X → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _
theorem square (f : X → ℝ) : l2 f ^ 2 = avg (fun x => (f x)^2) := by
  apply Real.sq_sqrt
  unfold avg
  positivity

theorem cauchy (f g : X → ℝ) :
    |avg (fun x => f x * g x)| ≤ l2 f * l2 g := by
  have q : (avg (fun x => f x * g x))^2 ≤ (l2 f * l2 g)^2 := by
    rw [mul_pow,square,square]
    unfold avg
    rw [div_pow,div_mul_div_comm,← pow_two]
    exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)
  have a := Real.sqrt_le_sqrt q
  rwa [Real.sqrt_sq_eq_abs,Real.sqrt_sq (mul_nonneg (nn f) (nn g))] at a

theorem indicator_l2 (a : X → Bool) : l2 (indicator a) = √(density a) := by
  have eq : (fun x => (indicator a x)^2) = indicator a := by
    funext x
    cases d : a x <;> simp [indicator,d]
  rw [l2,eq,density]

theorem density_nonneg (a : X → Bool) : 0 ≤ density a := by
  unfold density avg
  exact div_nonneg (Finset.sum_nonneg (by intro x _; unfold indicator; split <;> simp))
    (Nat.cast_nonneg _)

variable {α η : ℝ} {T : (X → ℝ) → X → ℝ}

theorem supported_avg {a : X → Bool} {f : X → ℝ} (s : Supported a f)
    (small : density a ≤ α) : |avg f| ≤ √α * l2 f := by
  have eq : (fun x => indicator a x * f x) = f := by
    funext x
    cases h : a x
    · simp [indicator,h,s x h]
    · simp [indicator,h]
  have c := cauchy (indicator a) f
  rw [eq,indicator_l2] at c
  exact c.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt small) (nn f))

omit [Fintype X] in
theorem masked (a : X → Bool) (f : X → ℝ) : Supported a (mask a f) := by
  intro x h
  simp [mask,h]

theorem one_step (mix : Mixing T η) (bias : 0 ≤ η)
    {a b : X → Bool} (ha : density a ≤ α) (hb : density b ≤ α)
    {g : X → ℝ} (s : Supported b g) :
    l2 (mask a (T g)) ≤ (α+η)*l2 g := by
  let f := mask a (T g)
  have nnα := (density_nonneg a).trans ha
  have eq : (fun x => (f x)^2) = (fun x => f x * T g x) := by
    funext x
    cases h : a x <;> simp [f,mask,h,pow_two]
  have hmean : avg f * avg g ≤ α * l2 f * l2 g := by
    calc
      _ ≤ |avg f| * |avg g| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (√α * l2 f) * (√α * l2 g) :=
        mul_le_mul (supported_avg (masked a (T g)) ha) (supported_avg s hb)
          (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (nn f))
      _ = (√α)^2 * l2 f * l2 g := by ring
      _ = _ := by rw [Real.sq_sqrt nnα]
  have cmp : l2 f * l2 f ≤ l2 f * ((α+η)*l2 g) := by
    rw [← pow_two,square,eq]
    linarith only [hmean,(abs_le.mp (mix f g)).2]
  rcases (nn f).eq_or_lt with he | hp
  · exact he.ge.trans (mul_nonneg (add_nonneg nnα bias) (nn g))
  · exact le_of_mul_le_mul_left cmp hp

def walk (T : (X → ℝ) → X → ℝ) (A : ℕ → X → Bool) : ℕ → ℕ → X → ℝ
  | 0, i => indicator (A i)
  | t+1, i => mask (A i) (T (walk T A t (i+1)))

omit [Fintype X] in
theorem walk_support (T : (X → ℝ) → X → ℝ) (A : ℕ → X → Bool) (t i : ℕ) :
    Supported (A i) (walk T A t i) := by
  cases t with
  | zero => intro x h; simp [walk,indicator,h]
  | succ => exact masked _ _

theorem walk_l2 (mix : Mixing T η) (bias : 0 ≤ η)
    (A : ℕ → X → Bool) (t i : ℕ) (small : ∀ j, i ≤ j → j ≤ i+t → density (A j) ≤ α) :
    l2 (walk T A t i) ≤ (α+η)^t * √α := by
  induction t generalizing i with
  | zero => rw [walk,indicator_l2,pow_zero,one_mul]; exact Real.sqrt_le_sqrt (small i le_rfl le_rfl)
  | succ t ih =>
    have u := small i le_rfl (by omega)
    have a := ih (i+1) (fun j hj h => small j (by omega) (by omega))
    rw [walk,pow_succ',mul_assoc]
    exact (one_step mix bias u (small (i+1) (by omega) (by omega))
      (walk_support T A t (i+1))).trans
      (mul_le_mul_of_nonneg_left a (add_nonneg ((density_nonneg _).trans u) bias))

theorem walk_bound (mix : Mixing T η) (bias : 0 ≤ η)
    (A : ℕ → X → Bool) (t : ℕ) (small : ∀ j, j ≤ t → density (A j) ≤ α) :
    avg (walk T A t 0) ≤ α * (α+η)^t := by
  have nnα := (density_nonneg _).trans (small 0 (Nat.zero_le t))
  calc
    _ ≤ |avg (walk T A t 0)| := le_abs_self _
    _ ≤ √α * l2 (walk T A t 0) :=
      supported_avg (walk_support T A t 0) (small 0 (Nat.zero_le t))
    _ ≤ √α * ((α+η)^t * √α) := mul_le_mul_of_nonneg_left
      (walk_l2 mix bias A t 0 (fun j _ hj => small j (by omega))) (Real.sqrt_nonneg _)
    _ = (√α)^2 * (α+η)^t := by ring
    _ = _ := by rw [Real.sq_sqrt nnα]


variable {Z : Type} [Fintype Z]

theorem avg_equiv (e : X ≃ Z) (f : Z → ℝ) : avg f = avg (fun x => f (e x)) := by
  rw [avg,avg,e.sum_comp f,Fintype.card_congr e]

theorem avg_prod (f : X × Z → ℝ) :
    avg f = avg (fun x : X => avg (fun z : Z => f (x,z))) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  ring

def transition (step : X → Z → X) (g : X → ℝ) (x : X) :=
  avg (fun z => g (step x z))

def hits (step : X → Z → X) (A : ℕ → X → Bool) :
    (t : ℕ) → ℕ → X → (Fin t → Z) → Bool
  | 0, i, x, _ => A i x
  | t+1, i, x, z =>
    A i x && hits step A t (i+1) (step x (z 0)) (fun j => z j.succ)

omit [Fintype X] in
theorem conditional (step : X → Z → X) (A : ℕ → X → Bool) (t i : ℕ) (x : X) :
    avg (indicator (hits step A t i x)) = walk (transition step) A t i x := by
  induction t generalizing i x with
  | zero => cases b : A i x <;> simp [avg,indicator,hits,walk,b]
  | succ t ih =>
    rw [avg_equiv (Fin.consEquiv (fun _ : Fin (t+1) => Z)),avg_prod]
    cases a : A i x
    · simp [avg,indicator,hits,a,walk,mask]
    · rw [walk,mask,if_pos a,transition]
      apply congrArg avg
      funext z
      rw [← ih (i+1) (step x z)]
      apply congrArg avg
      funext rest
      simp [indicator,hits,a,Fin.consEquiv]

def allHits (step : X → Z → X) (A : ℕ → X → Bool) (t : ℕ)
    (u : X × (Fin t → Z)) := hits step A t 0 u.1 u.2

theorem finite_walk_bound (step : X → Z → X) (mix : Mixing (transition step) η)
    (bias : 0 ≤ η) (A : ℕ → X → Bool) (t : ℕ)
    (small : ∀ j, j ≤ t → density (A j) ≤ α) :
    density (allHits step A t) ≤ α * (α+η)^t := by
  rw [density,avg_prod]
  change avg (fun x => avg (indicator (hits step A t 0 x))) ≤ _
  simp_rw [conditional]
  exact walk_bound mix bias A t small

theorem density_card (a : X → Bool) :
    density a = ((Finset.univ.filter (fun x => a x = true)).card : ℝ) /
      (Fintype.card X : ℝ) := by
  simp [density,avg,indicator,Finset.sum_boole]


/-- Equation (1), counting the uniform starting point and all t-1
successive labels, including repeated labels and repeated increments. -/
theorem eq01 (step : X → Z → X) (mix : Mixing (transition step) η)
    (bias : 0 ≤ η) (A : ℕ → X → Bool) {t : ℕ} (pos : 0 < t)
    (small : ∀ j, j < t → density (A j) ≤ α) :
    density (allHits step A (t-1)) ≤ α * (α+η)^(t-1) :=
  finite_walk_bound step mix bias A (t-1) (fun j hj => small j (by omega))

theorem walk_count [Nonempty X] [Nonempty Z]
    (step : X → Z → X) (mix : Mixing (transition step) η)
    (bias : 0 ≤ η) (A : ℕ → X → Bool) (t : ℕ)
    (small : ∀ j, j ≤ t → density (A j) ≤ α) :
    ((Finset.univ.filter (fun u => allHits step A t u = true)).card : ℝ) ≤
      α * (α+η)^t * ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)^t) := by
  have b := finite_walk_bound step mix bias A t small
  rw [density_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at b
  exact (div_le_iff₀ (by positivity)).mp b

end
end FlowShop.Walk
