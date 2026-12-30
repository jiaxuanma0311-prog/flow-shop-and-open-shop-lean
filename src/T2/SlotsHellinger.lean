import Chi

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.Entropy Finset Real
noncomputable section
set_option maxHeartbeats 520000

def h2 (x y : ℝ) := (√x - √y)^2

theorem h2nn (x y) : 0 ≤ h2 x y := sq_nonneg _
theorem h2symm (x y) : h2 x y = h2 y x := by unfold h2;ring
theorem h2step (x y z) : h2 x z ≤ 2*(h2 x y + h2 y z) := by
  unfold h2
  linarith [sq_nonneg (√x+√z-2*√y)]

theorem h2le {x y} (a : 0 ≤ x) (b : 0 ≤ y) :
    h2 x y ≤ |x-y| := by
  unfold h2
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith [Real.sq_sqrt a,Real.sq_sqrt b,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (sqrt_nonneg x)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith [Real.sq_sqrt a,Real.sq_sqrt b,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (sqrt_nonneg y)]

theorem chi_h2 {x y} (a : 0 ≤ x) (b : 0 ≤ y) :
    h2 x y ≤ χ x y ∧ χ x y ≤ 2*h2 x y := by
  rcases (add_nonneg a b).eq_or_lt with e|e
  · have xx : x = 0 := by linarith
    have yy : y = 0 := by linarith
    simp [χ,h2,xx,yy]
  have l : x+y ≤ (√x+√y)^2 := by
    linarith [Real.sq_sqrt a,Real.sq_sqrt b,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
  have u : (√x+√y)^2 ≤ 2*(x+y) := by
    linarith [Real.sq_sqrt a,Real.sq_sqrt b,sq_nonneg (√x-√y)]
  have eq : (x-y)^2 = h2 x y * (√x+√y)^2 := by
    unfold h2
    rw [←mul_pow]
    congr 1
    linarith [Real.sq_sqrt a,Real.sq_sqrt b]
  rw [χ,eq,le_div_iff₀ e,div_le_iff₀ e]
  exact ⟨mul_le_mul_of_nonneg_left l (h2nn _ _),
    by linarith only [mul_le_mul_of_nonneg_left u (h2nn x y)]⟩

theorem h2_div {x y} (a : 0 ≤ x) (b : 0 < y) :
    h2 x y + x-y ≤ term x y := term_low a b

theorem h2scale {t : ℝ} (a : 0 ≤ t) (x y : ℝ) :
    h2 (t*x) (t*y) = t*h2 x y := by
  rw [h2,h2,sqrt_mul a,sqrt_mul a,←mul_sub,mul_pow,sq_sqrt a]

theorem h2add {x y u v} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ u) (d : 0 ≤ v) :
    h2 (x+u) (y+v) ≤ h2 x y + h2 u v := by
  have e : √x*√y+√u*√v ≤ √(x+u)*√(y+v) := by
    rw [←sqrt_mul (add_nonneg a c),le_sqrt (by positivity) (by positivity)]
    have i : (√x*√y)^2=x*y := by rw [mul_pow,sq_sqrt a,sq_sqrt b]
    have j : (√u*√v)^2=u*v := by rw [mul_pow,sq_sqrt c,sq_sqrt d]
    have k : (√x*√v)^2=x*v := by rw [mul_pow,sq_sqrt a,sq_sqrt d]
    have l : (√u*√y)^2=u*y := by rw [mul_pow,sq_sqrt c,sq_sqrt b]
    linarith [sq_nonneg (√x*√v-√u*√y)]
  unfold h2
  linarith [sq_sqrt a,sq_sqrt b,sq_sqrt c,sq_sqrt d,sq_sqrt (add_nonneg a c),
    sq_sqrt (add_nonneg b d)]

theorem h2mix {x y u v t} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ u) (d : 0 ≤ v)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    h2 ((1-t)*x+t*u) ((1-t)*y+t*v) ≤ (1-t)*h2 x y+t*h2 u v := by
  have q := sub_nonneg.mpr hi
  rw [←h2scale q,←h2scale lo]
  exact h2add (mul_nonneg q a) (mul_nonneg q b) (mul_nonneg lo c) (mul_nonneg lo d)

theorem h2group {X : Type} (s : Finset X) (p q : X → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x) :
    h2 (∑ x ∈ s, p x) (∑ x ∈ s, q x) ≤ ∑ x ∈ s, h2 (p x) (q x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h2]
  | @insert i s hn ih =>
    have m := fun x hx => hp x (mem_insert_of_mem hx)
    have n := fun x hx => hq x (mem_insert_of_mem hx)
    rw [sum_insert hn,sum_insert hn,sum_insert hn]
    exact (h2add (hp i (mem_insert_self _ _)) (hq i (mem_insert_self _ _))
      (sum_nonneg m) (sum_nonneg n)).trans (add_le_add_left (ih m n) _)

theorem h2_law {X : Type} [Fintype X] (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (ac : ∀ i, 0 < p i → 0 < q i)
    (a : ∑ i, p i = 1) (b : ∑ i, q i = 1) :
    ∑ i, h2 (p i) (q i) ≤ Reveal.kl p q := by
  have each (i : X) : h2 (p i) (q i)+p i-q i ≤ term (p i) (q i) := by
    rcases (hp i).eq_or_lt with e|e
    · simp [←e,h2,term_zero,sq_sqrt (hq i)]
    exact h2_div (hp i) (ac i e)
  have h := sum_le_sum (s:=univ) fun i _ => each i
  rwa [sum_sub_distrib,sum_add_distrib,a,b,add_sub_cancel_right] at h

#print axioms h2_law
#print axioms h2group
#print axioms chi_h2

end
end FinalT2.Path.Slots

