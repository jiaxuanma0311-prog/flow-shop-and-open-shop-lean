import Mathlib.Data.Real.Basic

namespace ShopModel

/-- A feasible schedule by a specified deadline. The conflict relation
compares distinct operations sharing a machine or a job. The order
relation contains all ordered pairs required by a prescribed route. -/
structure Feasible {ι : Type*} (p : ι → ℕ) (before conflict : ι → ι → Prop)
    (start : ι → ℝ) (deadline : ℝ) : Prop where
  nonneg : 0 ≤ deadline
  times : ∀ i, 0 ≤ start i ∧ start i + (p i : ℝ) ≤ deadline
  route : ∀ i j, before i j → start i + (p i : ℝ) ≤ start j
  separated : ∀ i j, conflict i j → 0 < p i → 0 < p j →
    start i + (p i : ℝ) ≤ start j ∨ start j + (p j : ℝ) ≤ start i

def Achievable {ι : Type*} (p : ι → ℕ) (before conflict : ι → ι → Prop) (C : ℝ) : Prop :=
  ∃ start, Feasible p before conflict start C

end ShopModel
