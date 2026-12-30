import JointBothCosts
import JointAllowance
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable (h : ℕ) (p q : Clock T → Law (Trace Word T))
theorem fee_same (e : Law (Clock T)) : fee h e e p q 1 1 = 0 := by
  have same (x : ℝ) (nn : 0 ≤ x) : fork x x = 0 :=
    le_antisymm ((fork_high nn nn).trans (by simp [χ])) (fork_nn nn nn)
  have eq (u : Clock T → Law (Trace Word T)) (i : Clock T) :
      blend e u 1 (group h) i = law e (group h) i := by unfold blend;ring
  unfold fee
  simp only [eq,same _ (law_nn _ _ _),sum_const_zero,zero_div]

theorem fee_mix (small : c.β ≤ 1/4) (t : ℝ) :
    fee h e (right c small e p) p q (1-t) ((1-t)*(1/(1+2*c.β))) =
      mixJ c t e p q (group h) := by
  let g : Bin T := group h
  have lawRight : law (right c small e p) g = fun i =>
      (1-2*c.β)*law e g i + 2*c.β*lhs e p g i := by
    funext i
    rw [law,right_E]
    unfold rightIn
    rw [Law.plus,Law.scale,Law.scale]
    rfl
  have outRight : law (finish (right c small e p) q) g = rhs e p q g c := by
    rw [end_eq]
    exact funext fun _ => right_E _ _ _ _ _
  unfold fee blend
  change (∑ i, fork (law (finish e p) g i + _ * (law e g i-law (finish e p) g i))
    (law (finish (right c small e p) q) g i + _ * (law (right c small e p) g i -
      law (finish (right c small e p) q) g i)))/2 = _
  rw [lawRight,outRight,end_eq]
  rfl

end
end FlowShop.CurrentPaths.Joint.Survival
