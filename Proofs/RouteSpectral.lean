import RouteCheck

namespace SharpFlow.Tests
open FlowShop FlowShop.Walk
noncomputable section

/-- The operator-norm conclusion of FHY26 for a fixed degree.
    Vertex and port multiplicities are counted in the transition. -/
def Spectral {X Z : Type} [Fintype X] [Fintype Z] (s : X → Z → X) :=
  ∀ f, avg f = 0 → l2 (transition s f) ≤ 2 * Real.sqrt (2 / Fintype.card Z) * l2 f

variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
  (step : X → Z → X)

theorem centered (g : X → ℝ) : avg (fun x => g x - avg g) = 0 ∧
    l2 (fun x => g x - avg g) ≤ l2 g := by
  have one : avg (fun _ : X => avg g) = avg g := Game.avg_const _
  have sub : avg (fun x => g x - avg g) = avg g - avg (fun _ : X => avg g) :=
    Game.avg_sub _ _
  refine ⟨by rw [sub,one,sub_self],?_⟩
  apply Real.sqrt_le_sqrt
  change Game.avg (fun x => (g x - Game.avg g)^2) ≤ Game.avg (fun x => g x^2)
  have eq (x) : (g x - Game.avg g)^2 =
      g x^2 - (2*Game.avg g)*g x + Game.avg g^2 := by ring
  simp_rw [eq,Game.avg_add,Game.avg_sub,Game.avg_mul,Game.avg_const]
  nlinarith [sq_nonneg (Game.avg g)]

theorem mix (spec : Spectral step) :
    Mixing (transition step) (2 * Real.sqrt (2 / Fintype.card Z)) := by
  intro f g
  let g₀ := fun x => g x - avg g
  have eq (x) : transition step g₀ x = transition step g x - avg g := by
    change Game.avg (fun z => g (step x z) - avg g) = _
    rw [Game.avg_sub,Game.avg_const]
    rfl
  have h : avg (fun x => f x * transition step g x) - avg f * avg g =
      avg (fun x => f x * transition step g₀ x) := by
    simp_rw [eq,mul_sub]
    exact ((Game.avg_sub _ _).trans
      (congrArg (fun t => avg (fun x => f x * transition step g x) - t)
        (Game.avg_right f (avg g)))).symm
  rw [h]
  refine (cauchy f _).trans ?_
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((spec g₀ (centered g).1).trans
      (mul_le_mul_of_nonneg_left (centered g).2 (by positivity))) (nn f)

/-- The stated fixed degree suffices for both levels of sampling. -/
theorem mix13 (deg : Fintype.card Z = 2^13) (spec : Spectral step) :
    Mixing (transition step) (1/32) := by
  have h : 2 * Real.sqrt (2 / Fintype.card Z) = 1/32 := by
    rw [deg]
    have eq : (2:ℝ)/((↑((2:ℕ)^13)):ℝ) = ((1:ℝ)/64)^2 := by norm_num
    rw [eq,Real.sqrt_sq (by norm_num)]
    norm_num
  rw [←h]
  exact mix step spec

end
end SharpFlow.Tests

