import GameRows

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {P : ℕ} [Fact P.Prime]
variable {X Y E I J S : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J] [Fintype S] [Nonempty S]

theorem prime_game (G : Model (ZMod P) X Y E I J S) (sound : G.ValueLE (1 / (P:ℝ)^2))
    (mu : Fin P → X → (Slot G.o → ZMod P) → ℝ)
    (hn : ∀ i x d, 0 ≤ mu i x d) (hm : ∀ i x, ∑ d, mu i x d ≤ 1) :
    ∃ y u, ∀ i, (∑ e, G.w y e * ∑ d, mu i (G.src y e) d *
      ind (orthogonal d (W G.o (G.C (G.src y e)) (G.idx y e) u))) ≤ 3 / (P:ℝ) := by
  have cq : cardR (ZMod P) = P := by simp [cardR,ZMod.card]
  obtain ⟨y,u,h⟩ := lemma4 G (expand G.o) (by rwa [cq]) (by simp [ZMod.card]) mu hn hm
  refine ⟨y,u,fun i => ?_⟩
  have a := h i
  rw [Model.accept,Fintype.sum_prod_type,cq] at a
  simpa only [Model.test,Model.mass,accepted_iff,Finset.mul_sum,mul_assoc] using a

#print axioms prime_game

end
end FlowShop.Game
