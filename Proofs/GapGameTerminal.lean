import GapGameSat

namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section

/-- A Boolean-only contract for the predicate parameter in elimination.
    It is independent of the prime used by the linear tests. -/
def HasNet (b : ℕ) (M : Bundle) (u : ℕ) : Prop := Nonempty (M.BooleanSize u b)

theorem from_formula {V : Type} [Fintype V] [Nonempty V] {u b : ℕ}
    (φ : (V → Bool) → Bool) (f : Formula V)
    (agrees : ∀ y, φ y = f.eval y)
    (size : Fintype.card V + f.size ≤ (u^(32*b))^2) :
    HasNet b (base φ) u := by
  have eq : φ = f.check := funext agrees
  subst φ
  have lim : 1 ≤ u^(32*b) := by
    have h : 0 < Fintype.card V := Fintype.card_pos
    by_contra! no
    rw [show u^(32*b) = 0 by omega,zero_pow (by decide)] at size
    omega
  exact ⟨{ I := f.Index, J := Unit, net := f.present,
           tape := f.size_bound.trans size, index := by simpa using lim }⟩

/-- A round invariant may impose additional restrictions (for example
    a precise bound on a binary circuit description) beyond HasNet. -/
theorem finish {b P : ℕ} [Fact P.Prime] {Ready : Bundle → ℕ → Prop}
    (boolean : ∀ M u, Ready M u → M.game.LocalSizes u b → HasNet b M u)
    (M : Bundle) (u : ℕ) (ready : Ready M u) (sizes : M.game.LocalSizes u b) :
    Nonempty (M.Verifier P u b) :=
  ⟨(boolean M u ready sizes).some.verifier P⟩

theorem finish_net {b P : ℕ} [Fact P.Prime] (M : Bundle) (u : ℕ)
    (ready : HasNet b M u) (_ : M.game.LocalSizes u b) : Nonempty (M.Verifier P u b) :=
  ⟨ready.some.verifier P⟩

/-- An isolated empty alphabet on the left is never introduced. -/
theorem input_inhabited {M : Bundle} {u b h : ℕ} (r : M.Input u b h)
    (hu : 16 ≤ u) : Nonempty (r.next hu).L :=
  ⟨fun _ _ => Classical.arbitrary r.A,Classical.arbitrary M.S⟩

#print axioms from_formula
#print axioms finish_net
end
end FlowShop.Game.Projection.Bundle
