import GapGameTranslate

namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section
namespace Compact
variable {M : Bundle} {u b T : ℕ} (P : Compact M u b)
variable {R J A Z : Type} (D : M.game.Decoder R J A Z)

/-- A local decoder sees a relation on words specified entirely by
    Boolean constraints. Coordinates off the vertex are unrestricted. -/
def allowed (x : M.X) (w : M.E → M.S) : Prop :=
  ∃ v, (P.net.net x).Accept P.net.o v ∧
    ∀ e, M.game.left e = x → v ∘ P.net.wires e = P.net.bits (w e)

theorem allowed_iff (x w) :
    P.allowed x w ↔ ∃ a, M.game.valid x a ∧
      ∀ e, M.game.left e = x → M.game.proj e a = w e := by
  rw [allowed,P.net.relation x (fun e => P.net.bits (w e))]
  constructor
  · rintro ⟨a,h,p⟩
    exact ⟨a,h,fun e he => P.net.bits.injective (p e he)⟩
  · rintro ⟨a,h,p⟩
    exact ⟨a,h,fun e he => congrArg P.net.bits (p e he)⟩

theorem glue (owner : Z → M.X)
    (locality : ∀ e r j, owner (D.q e r j) = M.game.left e)
    (perfect : ∀ x w, P.allowed x w → ∃ f : Z → A,
      ∀ e, M.game.left e = x → ∀ r, D.sym e r (fun j => f (D.q e r j)) = some (w e)) :
    D.PerfectDecode := by
  intro a valid
  have good (x : M.X) := perfect x (fun e => M.game.proj e (a x))
    ((P.allowed_iff x _).mpr ⟨a x,valid x,fun _ _ => rfl⟩)
  choose f ok using good
  refine ⟨fun z => f (owner z) z,?_⟩
  intro e r
  simp only [locality]
  exact ok (M.game.left e) e rfl r

variable [Fintype J] [Fintype R]
/-- Robust list decoding of the Boolean relation is sufficient.
    Neither the proof strings nor the list carry game labels. -/
def localList (T : ℕ) := ∀ f : Z → A, ∀ x : M.X,
  ∃ (list : Fin (2*T) → M.E → M.S) (cap : R → M.E → ℝ),
    (∀ r e, 0 ≤ cap r e) ∧
    (∀ r e, M.game.left e = x → ∀ row s,
      D.sym e r row = some s → (¬ ∃ i, P.allowed x (list i) ∧ list i e = s) →
        avg (fun j => ind (row j = f (D.q e r j))) ≤ cap r e) ∧
    (avg (fun r => ∑ e, ind (M.game.left e = x) * cap r e) ≤
      (∑ e, ind (M.game.left e = x)) * (1/(T:ℝ)))

theorem transfer (h : P.localList D T) : D.Robust T := by
  intro f x
  obtain ⟨L,c,nonneg,major,total⟩ := h f x
  let a (i : Fin (2*T)) : M.L :=
    if t : P.allowed x (L i) then ((P.allowed_iff x _).mp t).choose
    else P.net.defaultLabel.some
  refine ⟨a,c,nonneg,?_,total⟩
  intro r e he row s decoded bad
  refine major r e he row s decoded ?_
  rintro ⟨i,t,eq⟩
  apply bad
  refine ⟨i,?_⟩
  have ok := ((P.allowed_iff x _).mp t).choose_spec
  change M.game.valid (M.game.left e) (a i) ∧ M.game.proj e (a i) = s
  unfold a
  rw [dif_pos t,he]
  exact ⟨ok.1,(ok.2 e he).trans eq⟩

#print axioms transfer
#print axioms glue
end Compact
end
end FlowShop.Game.Projection.Bundle
