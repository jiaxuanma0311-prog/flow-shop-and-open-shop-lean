import RouteSize
import Mathlib.LinearAlgebra.Projection

namespace SharpFlow.Tests
open FlowShop.Game
noncomputable section
variable {E X Y H S I J : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [Fintype J]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)

/-- The coordinate order is (level,shift) in the walk alphabet. -/
def flatten : Start G B →ₗ[ZMod (t+1)] Row (ZMod (t+1)) (Slot B.o) where
  toFun := row G B
  map_add' := by intro x y; funext a; cases a <;> rfl
  map_smul' := by intro c x; funext a; cases a <;> rfl

def projection (u : Seed (ZMod (t+1)) J) (e : E) :
    Start G B →ₗ[ZMod (t+1)] space G B u e :=
  let S := space G B u e
  let h := S.exists_isCompl
  (S.linearProjOfIsCompl h.choose h.choose_spec).comp (flatten G B)

def maps (u : Seed (ZMod (t+1)) J) (e : E) :=
  (projection G B u e).toAddMonoidHom

theorem maps_onto (u e) : Function.Surjective (maps G B u e) := by
  intro w
  let S := space G B u e
  let h := S.exists_isCompl
  let z : Start G B := (w.val none,fun i => w.val (some i))
  have eq : flatten G B z = w.val := by funext i; cases i <;> rfl
  refine ⟨z,?_⟩
  change S.linearProjOfIsCompl h.choose h.choose_spec (flatten G B z) = w
  rw [eq,Submodule.linearProjOfIsCompl_apply_left]

end
end SharpFlow.Tests

