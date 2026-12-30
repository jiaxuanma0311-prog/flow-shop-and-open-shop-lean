import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace FinalT1.Cost
noncomputable def fee (ω M : ℝ) (r c : ℕ) : ℝ :=
  let v : ℝ := max 1 c
  M*((r:ℝ)*v + v^(ω+2)*Real.log (2*v)^3)
end FinalT1.Cost
