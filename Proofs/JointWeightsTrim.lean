import JointWeightsMass
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints
open scoped Classical
noncomputable section
variable {T : ℕ}

open FlowShop.ResetKernel Finset

theorem corrected_le (c : Config) (flag : Bool) (t : Clock T)
    (p : Law (Trace Word T)) (f : Trace Word T → ℝ) (nn : ∀ a, 0 ≤ f a)
    (zero : ∀ a, f (Trace.erase t a) = 0) :
    (correct c flag t p).E f ≤ p.E f := by
  cases flag
  · exact le_rfl
  simp only [correct,↓reduceIte,Law.trimE]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (nonneg p.nn p.norm c.nn c.cap _)
  rw [zero]
  exact sub_nonpos.mpr (nn _)

/-- The discarded observation may have positive mass before correction
too. Setting its weight to zero is harmless on the whole test class. -/
theorem remove_one (c : Config) (flag : Bool) (t : Clock T)
    (p : Law (Trace Word T)) (W : Weight T) (hw : GoodWeight W) :
    ∃ u : Trace Word T → ℝ, (∀ a, 0 ≤ u a) ∧ (∀ a, u a ≤ 1) ∧
      ∀ f : Trace Word T → ℝ, (∀ a, f (Trace.erase t a) = 0) →
      (correct c flag t p).E (fun a => W t a * f a) =
        p.E (fun a => u a * f a) := by
  let w := fun a : Trace Word T => if a = Trace.erase t a then 0 else W t a
  have nn (a) : 0 ≤ w a := by unfold w; split;exact le_rfl;exact hw.1 t a
  have cap (a) : w a ≤ 1 := by unfold w; split;exact zero_le_one; exact hw.2 t a
  have dom (f : Trace Word T → ℝ) (fn : ∀ a, 0 ≤ f a) :
      (correct c flag t p).E (fun a => w a * f (id a)) ≤ p.E f := by
    apply (corrected_le _ _ _ _ _ (fun a => mul_nonneg (nn a) (fn a)) ?_).trans
    · exact p.mono (fun _ => mul_le_of_le_one_left (fn _) (cap _))
    · intro a
      have er : Trace.erase t a = Trace.erase t (Trace.erase t a) := rfl
      simp only [w,if_pos er,zero_mul]
  obtain ⟨u,lo,hi,h⟩ := reweight p _ id w nn dom
  refine ⟨u,lo,hi,?_⟩
  intro f zero
  have same : (fun a => W t a * f a) = (fun a => w a * f (id a)) := by
    funext a
    dsimp only [w,id_eq]
    split
    · next eq =>
      have ha := (congrArg f eq).trans (zero a)
      rw [ha,mul_zero,mul_zero]
    · rfl
  rw [same]
  exact h f

theorem remove (c : Config) (flag : Bool) (p : Clock T → Law (Trace Word T))
    (W : Weight T) (hw : GoodWeight W) :
    ∃ D : Weight T, GoodWeight D ∧ ∀ e (f : Weight T), (∀ t a, f t (Trace.erase t a) = 0) →
      weigh e (fun t => correct c flag t (p t)) W f = weigh e p D f := by
  choose D h using fun t => remove_one c flag t (p t) W hw
  refine ⟨D,⟨fun t => (h t).1,fun t => (h t).2.1⟩,?_⟩
  intro e f zero
  unfold weigh
  apply congrArg e.E
  funext t
  exact (h t).2.2 _ (zero t)
end
end FlowShop.CurrentPaths.Joint.Survival
