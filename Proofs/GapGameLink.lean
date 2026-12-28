import GapGameChain
import GapGameCommon

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable [Fintype E]

/-- This is the external Dinur--Steurer input, separated from the construction.
    Its hypothesis concerns the base game, not a repeated game's soundness. -/
def RepetitionAt (z : ℕ) :=
  ∀ (v : ℝ), 0 ≤ v → G.Sound v → (G.parallel (4*z)).Sound ((4*v)^z)

variable {V : Type} {φ : (V → Bool) → Bool} {G}
    [Fintype X] [Fintype Y] [Nonempty E] [Fintype S] [Nonempty S]
    {P z w d : ℕ} [Fact P.Prime]

/-- Endpoints of the game part of the reduction. The same port numbering
    and readout are used in both cases. -/
theorem Built.to_tests (chain : Built φ G (2*w))
    (B : G.LocalWires (ZMod P) I J)
    (hl : ∀ x, Fintype.card {e // G.left e = x} ≤ d)
    (hr : ∀ y, Fintype.card {e // G.right e = y} ≤ d)
    (hw : P ≤ w ^ z) (ds : G.RepetitionAt z) :
    ((∃ x, ∀ l, ¬ G.valid x l) ∧ ¬ Sat φ) ∨
    ∃ p : G.Ports d,
      (Sat φ → LocalWires.Coherent (G.parallel (4*z)) (ZMod P)
        none (B.circuit d) (B.index p)) ∧
      (¬ Sat φ → LocalWires.PassBound P (G.parallel (4*z))
        none (B.circuit d) (B.index p)) := by
  have gap := chain.separates
  by_cases legal : ∀ x, ∃ a, G.valid x a
  · obtain ⟨p⟩ := G.ports_exist hl hr
    refine Or.inr ⟨p,fun h => B.coherent p _ (gap.1 h),?_⟩
    intro no
    have h := (G.robust_iff legal).mp (gap.2 no)
    have r := ds _ (by positivity) h
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, mul_one] at r
    intro fi li fj dj mu hn hm
    exact B.repeated_test p legal hw r mu hn hm
  · push_neg at legal
    refine Or.inl ⟨legal,fun yes => ?_⟩
    obtain ⟨x,bad⟩ := legal
    obtain ⟨a,_,ha,_⟩ := gap.1 yes
    exact bad _ (ha x)

#print axioms Built.to_tests

end
end FlowShop.Game.Projection
