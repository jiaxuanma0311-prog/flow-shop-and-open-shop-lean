import T2.SchedScore

namespace FinalT2.Counter
open FlowShop FlowShop.Game SharpFlow Finset
open scoped Classical
open FlowShop.Walk (indicator density Mixing transition)
noncomputable section

variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

/-- Indicator of the test j positions ahead, using the actual counter
state and the prefix of a walk with t ports. -/
def current (step : X → Z → X) (A : ℕ → ℕ → X → Bool) :
    (t : ℕ) → ℕ → ℕ → ℕ → X → (Fin t → Z) → ℝ
  | _,0,i,w,x,_ => indicator (A i w) x
  | 0,_+1,_,_,_,_ => 0
  | t+1,j+1,i,w,x,z =>
      current step A t j (i+1) (next (A i) w x) (step x (z 0)) (fun l => z l.succ)

def expected (step : X → Z → X) (A : ℕ → ℕ → X → Bool) (t j i w : ℕ) (x : X) :=
  avg (current step A t j i w x)

omit [Fintype X] [Nonempty X] [Nonempty Z] in
theorem expected_step (step : X → Z → X) (A : ℕ → ℕ → X → Bool) (t j i w : ℕ) (x : X) :
    expected step A (t+1) (j+1) i w x =
      transition step (expected step A t j (i+1) (next (A i) w x)) x := by
  change Walk.avg (current step A (t+1) (j+1) i w x) = _
  rw [Walk.avg_equiv (Fin.consEquiv (fun _ : Fin (t+1) => Z)),Walk.avg_prod]
  have e (z : Z) (u : Fin t → Z) :
      current step A (t+1) (j+1) i w x ((Fin.consEquiv (fun _ : Fin (t+1) => Z)) (z,u)) =
        current step A t j (i+1) (next (A i) w x) (step x z) u := by
    simp [current,Fin.consEquiv]
  simp_rw [e]
  rfl

theorem expected_bound (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : ℕ → ℕ → X → Bool) (t j i : ℕ) (hj : j ≤ t) (b : ℝ)
    (mass : ∀ w, density (A (i+j) w) ≤ b) :
    Good (expected step A t j i) (b+1/40) := by
  induction t generalizing i j with
  | zero =>
    have z : j = 0 := by omega
    subst j
    have e : expected step A 0 0 i = fun w => indicator (A i w) := by
      funext w x; simp [expected,current,avg_const]
    rw [e]
    exact test _ _ mass
  | succ t ih =>
    cases j with
    | zero =>
      have e : expected step A (t+1) 0 i = fun w => indicator (A i w) := by
        funext w x; simp [expected,current,avg_const]
      rw [e]
      exact test _ _ mass
    | succ j =>
      have v := ih j (i+1) (by omega) (by rw [show i+1+j=i+(j+1) by omega]; exact mass)
      have e : expected step A (t+1) (j+1) i = fun w x =>
          transition step (expected step A t j (i+1) (next (A i) w x)) x :=
        funext fun w => funext fun x => expected_step _ _ _ _ _ _ _
      rw [e]
      exact propagate step mix (A i) v

theorem current_bound (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : ℕ → ℕ → X → Bool) (t j W : ℕ) (hj : j ≤ t) (b : ℝ)
    (hb : 0 ≤ b) (mass : ∀ w, w < W → density (A j w) ≤ b) :
    avg (fun u : Paths X Z t => current step (guarded W A) t j 0 0 u.1 u.2) ≤ b+1/40 := by
  have mc (w) : density (guarded W A (0+j) w) ≤ b := by
    by_cases h : w < W
    · unfold guarded; simp only [if_pos h,Nat.zero_add]; exact mass _ h
    · simpa [density,Walk.avg,guarded,h,indicator] using hb
  change Walk.avg (fun u : Paths X Z t => current step (guarded W A) t j 0 0 u.1 u.2) ≤ _
  rw [Walk.avg_prod]
  exact mean_bound (expected_bound _ mix _ _ _ _ hj _ mc) 0


/-- The counter has left the outer window after at least W failures. -/
def late {t : ℕ} (step : X → Z → X) (A : ℕ → ℕ → X → Bool)
    (W : ℕ) (u : Paths X Z t) :=
  (W:ℝ) + score step (guarded W A) t 0 0 u.1 u.2 ≤ ((t+1:ℕ):ℝ)

omit [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
theorem late_blocks {W L t : ℕ} (step : X → Z → X) (A : ℕ → ℕ → X → Bool)
    (u : Paths X Z t) (bad : late step A W u) :
    ¬Inner.Traversed step W L A u := by
  rintro ⟨a,b,ok,prog,inside⟩
  have q := timely step A t 0 0 u.1 u.2 a b ok prog
    (by simpa only [Nat.zero_add] using inside) (by simp)
  unfold late at bad
  push_cast at q bad
  linarith

theorem failure_rate {W t : ℕ} {B : Type} [Fintype B] [Nonempty B]
    (step : X → Z → X) (few : 2^18*W ≤ t+1)
    (mix : Mixing (transition step) (1/32))
    (A : B → ℕ → ℕ → X → Bool)
    (best : B → ℕ → ℝ) (nn : ∀ v i, 0 ≤ best v i)
    (mass : ∀ v j, j < t+1 → ∀ w, w < W → density (A v j w) ≤ best v j)
    (energy : avg (fun v => ∑ j ∈ range (t+1), best v j) ≤
      ((t+1:ℕ):ℝ)*(8/9+1/256)) :
    1/16 < avg (fun v : B × Paths X Z t => ind (late step (A v.1) W v.2)) := by
  let f := fun v (u : Paths X Z t) => score step (guarded W (A v)) t 0 0 u.1 u.2
  have upper (v) : avg (f v) ≤ (∑ j ∈ range (t+1), best v j) + ((t+1:ℕ):ℝ)/40 := by
    have mc (j) (hj : j < t+1) (w) : density (guarded W (A v) j w) ≤ best v j := by
      by_cases h : w < W
      · unfold guarded; simp only [if_pos h]; exact mass v j hj w h
      · simpa [density,Walk.avg,guarded,h,indicator] using nn v j
    have h := walk_bound step mix (guarded W (A v)) (best v) t mc
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
    unfold f
    linarith
  have hi := avg_mono upper
  rw [avg_add,avg_const] at hi
  have point (v : B × Paths X Z t) :
      ((t+1:ℕ):ℝ) - W - f v.1 v.2 ≤ ((t+1:ℕ):ℝ)*ind (late step (A v.1) W v.2) := by
    unfold f
    by_cases h : late step (A v.1) W v.2
    · rw [show ind _ = 1 from if_pos h,mul_one]
      linarith only [Nat.cast_nonneg (α:=ℝ) W,
        nonneg step (guarded W (A v.1)) t 0 0 v.2.1 v.2.2]
    · rw [show ind _ = 0 from if_neg h,mul_zero]
      unfold late at h
      linarith
  have lo := avg_mono point
  rw [avg_sub,avg_const,avg_mul,avg_prod (fun v : B × Paths X Z t => f v.1 v.2)] at lo
  rw [avg_flip f] at hi
  have small : (2:ℝ)^18*W ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast few
  have pos : 0 < ((t+1:ℕ):ℝ) := by positivity
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [lo,hi,energy,small,pos]

#print axioms current_bound
#print axioms failure_rate
end
end FinalT2.Counter
