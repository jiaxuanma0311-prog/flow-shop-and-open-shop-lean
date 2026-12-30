import SeedNet
import Walk
namespace FlowShop.CurrentPaths.Seed
open FlowShop.Walk Finset
noncomputable section
variable {X Z : Type}
def follow (p : X → Z → X) : (t : ℕ) → X → (Fin t → Z) → X
  | 0,x,_ => x
  | t+1,x,z => follow p t (p x (z 0)) (fun i => z i.succ)

theorem permutes (p : X → Z → X) (perm : ∀ z, Function.Bijective (fun x => p x z))
    (t : ℕ) (r : Fin t → Z) : Function.Bijective (fun x => follow p t x r) := by
  induction t with
  | zero => exact Function.bijective_id
  | succ t ih => exact (ih (fun i => r i.succ)).comp (perm (r 0))

variable [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
theorem avg_fixed (g : X → ℝ) (a : ℝ) :
    avg (fun x => g x-a) = avg g - a := by
  have e : avg (fun _ : X => a) = a := mean_const _
  conv => rhs; rhs; rw [← e]
  simp only [avg,sum_sub_distrib,sub_div]

omit [Nonempty X] [Nonempty Z] in
theorem norm_bound (p : X → Z → X) (mix : Mixing (transition p) (1/32))
    (g : X → ℝ) (center : avg g = 0) : l2 (transition p g) ≤ 1/32*l2 g := by
  let f := transition p g
  have u : l2 f * l2 f ≤ l2 f*(1/32*l2 g) := by
    have z := (abs_le.mp (mix f g)).2
    rw [center,mul_zero,sub_zero] at z
    rw [← pow_two,square]
    simp only [sq]
    exact z.trans_eq (by ring)
  rcases (nn f).eq_or_lt with h|h
  · exact le_trans h.ge (mul_nonneg (by norm_num) (nn g))
  · exact le_of_mul_le_mul_left u h

def smooth (p : X → Z → X) (g : X → ℝ) (t : ℕ) (x : X) :=
  avg (fun r => g (follow p t x r))

omit [Fintype X] [Nonempty X] [Nonempty Z] in
theorem smooth_next (p : X → Z → X) (g : X → ℝ) (t : ℕ) :
    smooth p g (t+1) = transition p (smooth p g t) := by
  funext x
  unfold smooth
  rw [avg_equiv (Fin.consEquiv (fun _ : Fin (t+1) => Z)),avg_prod]
  simp [follow,transition]

omit [Nonempty X] in
theorem smooth_avg (p : X → Z → X) (perm : ∀ z, Function.Bijective (fun x => p x z))
    (g : X → ℝ) (t : ℕ) : avg (smooth p g t) = avg g := by
  change mean (fun x => mean (fun r => g (follow p t x r))) = mean g
  rw [mean_commute]
  simp only [uniform_port (follow p t) (permutes p perm t),mean_const]

omit [Nonempty X] in
theorem power_bound (p : X → Z → X) (mix : Mixing (transition p) (1/32))
    (perm : ∀ z, Function.Bijective (fun x => p x z)) (g : X → ℝ) (z : avg g = 0)
    (t : ℕ) : l2 (smooth p g t) ≤ (1/32:ℝ)^t * l2 g := by
  induction t with
  | zero =>
    have e : smooth p g 0 = g := funext (fun i => mean_const (A:=Fin 0 → Z) (g i))
    rw [e,pow_zero,one_mul]
  | succ t ih =>
    rw [smooth_next,pow_succ',mul_assoc]
    exact (norm_bound p mix _ (by rw [smooth_avg p perm,z])).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem abs_avg (g : X → ℝ) : avg (fun i => |g i|) ≤ l2 g := by
  have h := (abs_le.mp (cauchy (fun _ : X => 1) (fun x => |g x|))).2
  have u : avg (fun _ : X => (1:ℝ)) = 1 := mean_const _
  simpa only [one_mul,l2,one_pow,u,Real.sqrt_one,sq_abs] using h

theorem mix_from_spectral (p : X → Z → X) (mix : Mixing (transition p) (1/32))
    (perm : ∀ z, Function.Bijective (fun x => p x z)) (t : ℕ) :
    mixes (follow p t) ((1/32:ℝ)^t) := by
  intro f
  let g := fun x => indicator f x - density f
  have z : avg g = 0 := by rw [avg_fixed,← density,sub_self]
  have lo := density_nonneg f
  have hi : density f ≤ 1 :=
    (mean_mono (g:=fun _ => (1:ℝ)) (f:=indicator f)
      (by intro; unfold indicator; split <;> norm_num)).trans_eq (mean_const _)
  have h : l2 g ≤ 1 := by
    have e : l2 g ^ 2 ≤ 1 := by
      rw [square]
      refine (mean_mono (g:=fun _ : X => (1:ℝ)) (f:=fun i => (g i)^2) ?_).trans_eq (mean_const _)
      intro i
      dsimp only [g,indicator]
      split <;> nlinarith
    nlinarith
  have a := (abs_avg (smooth p g t)).trans ((power_bound p mix perm g z t).trans
    (mul_le_of_le_one_right (by positivity) h))
  simp only [smooth,g,avg_fixed] at a
  exact a
end
end FlowShop.CurrentPaths.Seed

