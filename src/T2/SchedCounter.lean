import RouteSpectral

/- §3.4. Backward form of the counter estimate. A test branches into two
   possible continuation states. The centered value of either continuation
   contracts by 1/32. Pasting the two branches costs at most √2 ≤ 3/2. -/
namespace FinalT2.Counter
open FlowShop FlowShop.Game SharpFlow
open FlowShop.Walk (l2 nn square transition Mixing indicator density cauchy)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

omit [Nonempty X] in
theorem l2_add (f g : X → ℝ) :
    l2 (fun x => f x + g x) ≤ l2 f + l2 g := by
  have e (x) : (f x + g x)^2 = f x ^2 + 2 * (f x * g x) + g x^2 := by ring
  have s : l2 (fun x => f x + g x)^2 ≤ (l2 f + l2 g)^2 := by
    rw [square]
    change avg (fun x => (f x + g x)^2) ≤ _
    simp_rw [e,avg_add,avg_mul]
    have h : avg (fun x => f x * g x) ≤ l2 f*l2 g :=
      (le_abs_self _).trans (cauchy f g)
    have a : l2 f ^2 = avg (fun x => f x ^2) := square f
    have b : l2 g ^2 = avg (fun x => g x ^2) := square g
    nlinarith only [a,b,h]
  nlinarith only [s,nn f,nn g,nn (fun x => f x + g x)]

theorem half (a : X → Bool) :
    l2 (fun x => indicator a x - avg (indicator a)) ≤ 1/2 := by
  let f := indicator a
  have e (x) : (f x - avg f)^2 = f x - 2*avg f*f x + (avg f)^2 := by
    have b : f x ^2 = f x := by cases h : a x <;> simp [f,indicator,h]
    nlinarith only [b]
  have s : l2 (fun x => f x - avg f)^2 ≤ (1/2:ℝ)^2 := by
    rw [square]
    change avg (fun x => (f x - avg f)^2) ≤ _
    simp_rw [e,avg_add,avg_sub,avg_mul,avg_const]
    nlinarith [sq_nonneg (avg f - 1/2)]
  change l2 (fun x => f x - avg f) ≤ _
  nlinarith

omit [Nonempty X] [Nonempty Z] in
theorem contract (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (f : X → ℝ) (mean : avg f = 0) : l2 (transition step f) ≤ l2 f/32 := by
  let g := transition step f
  have a : avg (fun x => g x * g x) - avg g * avg f ≤ 1/32*l2 g*l2 f :=
    (abs_le.mp (mix g f)).2
  rw [mean,mul_zero,sub_zero] at a
  have b : l2 g ^2 = avg (fun x => g x*g x) := by
    rw [square]; simp only [pow_two]; rfl
  change l2 g ≤ _
  nlinarith only [a,b,nn g,nn f]

def Good (F : ℕ → X → ℝ) (b : ℝ) :=
  ∃ (τ : ℝ) (e : ℕ → X → ℝ), 0 ≤ τ ∧ ∀ w, avg (e w) = 0 ∧ l2 (e w) ≤ τ ∧
    ∀ x, F w x ≤ b - τ/20 + e w x

theorem mean_bound {F : ℕ → X → ℝ} {b : ℝ} (ok : Good F b) (w : ℕ) :
    avg (F w) ≤ b := by
  obtain ⟨τ,e,pos,h⟩ := ok
  have le := avg_mono (h w).2.2
  rw [avg_add,avg_const,(h w).1] at le
  linarith

theorem test (A : ℕ → X → Bool) (b : ℝ) (mass : ∀ w, density (A w) ≤ b) :
    Good (fun w => indicator (A w)) (b+1/40) := by
  refine ⟨1/2,fun w x => indicator (A w) x - avg (indicator (A w)),by norm_num,?_⟩
  intro w
  refine ⟨(Tests.centered _).1,half _,?_⟩
  intro x
  have h : avg (indicator (A w)) ≤ b := mass w
  linarith

omit [Nonempty X] in
theorem add {F G : ℕ → X → ℝ} {a b : ℝ} (f : Good F a) (g : Good G b) :
    Good (fun w x => F w x + G w x) (a+b) := by
  obtain ⟨σ,u,sp,h⟩ := f
  obtain ⟨τ,v,tp,k⟩ := g
  refine ⟨σ+τ,fun w x => u w x + v w x,add_nonneg sp tp,?_⟩
  intro w
  exact ⟨by rw [avg_add,(h w).1,(k w).1,zero_add],
    (l2_add _ _).trans (add_le_add (h w).2.1 (k w).2.1),
    fun x => by linarith only [(h w).2.2 x,(k w).2.2 x]⟩

def next (A : ℕ → X → Bool) (w : ℕ) (x : X) := if A w x then w else w+1

theorem propagate (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : ℕ → X → Bool) {F : ℕ → X → ℝ} {b : ℝ} (ok : Good F b) :
    Good (fun w x => transition step (F (next A w x)) x) b := by
  obtain ⟨τ,e,pos,h⟩ := ok
  let f := fun w => transition step (e w)
  let g := fun w x => f (next A w x) x
  have le (w) : l2 (f w) ≤ τ/32 :=
    (contract step mix _ (h w).1).trans (by linarith only [(h w).2.1])
  have norm (w) : l2 (g w) ≤ 3*τ/64 := by
    have pt (x) : g w x ^2 ≤ f w x ^2 + f (w+1) x^2 := by
      unfold g next
      split <;> nlinarith [sq_nonneg (f w x),sq_nonneg (f (w+1) x)]
    have z := avg_mono pt
    rw [avg_add] at z
    have q : l2 (g w)^2 ≤ l2 (f w)^2 + l2 (f (w+1))^2 := by
      rw [square,square,square]; exact z
    nlinarith only [q,pow_le_pow_left₀ (nn _) (le w) 2,
      pow_le_pow_left₀ (nn _) (le (w+1)) 2,pos,sq_nonneg τ]
  refine ⟨3*τ/64,fun w x => g w x - avg (g w),by positivity,?_⟩
  intro w
  refine ⟨(Tests.centered _).1,(Tests.centered _).2.trans (norm w),?_⟩
  intro x
  have μ : avg (g w) ≤ 3*τ/64 := by
    have z : avg (g w)^2 ≤ l2 (g w)^2 := by rw [square]; exact jensen _
    nlinarith only [z,norm w,nn (g w),pos]
  have z := avg_mono (fun t => (h (next A w x)).2.2 (step x t))
  rw [avg_add,avg_const] at z
  change transition step (F (next A w x)) x ≤ b - τ/20 + g w x at z
  linarith only [z,μ,pos]
end
end FinalT2.Counter

