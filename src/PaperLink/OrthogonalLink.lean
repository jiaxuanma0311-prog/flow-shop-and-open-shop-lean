import PaperLink.OrthogonalSpan
import PaperLink.EqSix

namespace PaperLink.Orthogonal
open FlowShop FlowShop.Game FlowShop.Game.Slice FinalT2.Fourier
noncomputable section
variable {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
    {P M : ℕ} (g : Fin P → Fin M → Seed K A → ℝ) (j : Fin P) (w : Fin M)

/-- The expansion obtained by dimension counting is exactly the one used
in the energy calculation, including its base term. -/
theorem identify
    (x : ((A → K) → ℝ) × ((A → K) → zeroMean K))
    (hx : assemble K A x = g j w) :
    x.1 = (fun z => avg (fun b => g j w (b,z))) ∧
    ∀ d, (x.2 d).val = component (FinalT2.Fourier.centered g j w) d := by
  let y : ((A → K) → ℝ) × ((A → K) → zeroMean K) :=
    (fun z => avg (fun b => g j w (b,z)),
      fun d => ⟨component (FinalT2.Fourier.centered g j w) d,
        (mem_zeroMean _).mpr (mean_component _ (zero g j w) d)⟩)
  have hy : assemble K A y = g j w := by
    funext t
    exact (split g j w t).symm
  have eq : x = y := (assemble_bijective K A).1 (hx.trans hy.symm)
  rw [eq]
  exact ⟨rfl,fun _ => rfl⟩

end
end PaperLink.Orthogonal
