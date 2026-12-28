import RouteBuild
import RouteSound
import GapDecision

namespace SharpFlow.Tests
open Finset FlowShop FlowShop.Game
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640
variable {E X Y H S I J T Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [AddCommGroup T] [Fintype Ω] [Nonempty Ω] [Fintype T] [Fintype Z] [Nonempty Z]
  [Fintype U] [Nonempty U]
  (R : ∀ u e, T →+ space G B u e)
  (inner : T × Ω → Z → T × Ω)
  (outer : ∀ y, Base G B y × Paths (T × Ω) Z t → U →
    Base G B y × Paths (T × Ω) Z t)


  (f : Family (t+1) Ω)

def reduction := (selected G B R inner outer f).routes
  ((table G B R inner outer).spectrum (paths G B R inner outer f))

theorem completeness
    (left : X → I → ZMod (t+1)) (right : Y → J → ZMod (t+1))
    (valid : ∀ x, Valid (B.C x) B.o (left x))
    (consistent : ∀ e, left (G.left e) ∘ B.idx e = right (G.right e)) :
    Nonempty (Routes.Layout (reduction G B R inner outer f)) := by
  apply Affine.has_layout (table G B R inner outer)
    (fun k => left (vertex G k))
    (fun j => right (index G B (T:=T) (Ω:=Ω) (Z:=Z) (U:=U) j).1)
  · intro j i _ _
    exact valid _
  · intro j i _ _
    simp only [table,vertex_label]
    rw [consistent]
    exact congrArg right (outerLetter G B outer (index G B j) i).1.1.property

variable [Fintype S] [Nonempty S]

theorem soundness
    (small : G.Sound (1 / ((t+1:ℕ):ℝ)^2))
    (onto : ∀ u e, Function.Surjective (R u e))
    (imix : Walk.Mixing (Walk.transition inner) (1/32))
    (omix : ∀ y, letI : Nonempty (Incoming G y) := populated G y
      Walk.Mixing (Walk.transition (outer y)) (1/32))
    {p d C : ℕ} {s : Grid} (big : 512 ≤ t+1)
    (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) p d f.size (t+1))
    (run : Compose.Schedule (reduction G B R inner outer f).matrix s
      (selected G B R inner outer f).count (Fintype.card (Job G B T Ω Z U)) C) :
    p*(t+1)^3*volume (selected G B R inner outer f).count
      (Fintype.card (Job G B T Ω Z U)) (t+1) < (4*d*512^2)*C := by
  exact sound G B (lineNo G B) (selected G B R inner outer f)
    ((table G B R inner outer).spectrum (paths G B R inner outer f)) f.path R small onto
    inner outer imix omix (represented G B R inner outer f) big f.pos hp ratio bound f.inc run

end
end SharpFlow.Tests

