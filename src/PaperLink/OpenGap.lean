import PaperLink.Open
import T4.Gap
import Mathlib.Tactic.Linarith

namespace PaperLink.OpenShop
open FinalT4

variable {n m : ℕ} (f : Formula (Fin n) (Fin m))

/-- The reduction's output, including all the zero entries, in the common
    real-time model. No hypothesis on distinct literals or variable usage. -/
theorem exact_gap :
    Balanced (output f) ∧ 2 ≤ Fintype.card (Index f) ∧
    (compileSAT f).1 = dense (output f) ∧
    (compileSAT f).2 ≤ 10^14 * (m+n+1)^4 ∧
    (SAT f → IsLeast {c : ℝ | Achievable (output f) c} 6) ∧
    (¬ SAT f → IsLeast {c : ℝ | Achievable (output f) c} 8) := by
  refine ⟨output_balanced f, by rw [dimension]; omega, compile_eq f, compile_cost f, ?_, ?_⟩
  · intro h
    obtain ⟨yes, least⟩ := yes_int f h
    simpa using real_optimum_of_gap yes (fun bad => by have := least _ bad; omega)
  · intro h
    obtain ⟨yes, least⟩ := no_int f h
    simpa using real_optimum_of_gap yes (fun bad => by have := least _ bad; omega)

/-- A sub-4/3 answer decides the original signed 3-CNF by a single comparison. -/
theorem read_answer {ρ c : ℝ} (ratio : ρ < 4/3)
    (valid : Achievable (output f) c)
    (bound : ∀ t, Achievable (output f) t → c ≤ ρ * t) :
    c < 8 ↔ SAT f := by
  obtain ⟨_, _, _, _, yes, no⟩ := exact_gap f
  constructor
  · intro h
    by_contra unsat
    have : (8:ℝ) ≤ c := (no unsat).2 valid
    exact (not_le.mpr h) this
  · intro sat
    have limit := bound 6 (yes sat).1
    linarith
end PaperLink.OpenShop
