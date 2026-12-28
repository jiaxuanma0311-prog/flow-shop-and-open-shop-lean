import RouteElim
import Mathlib.Tactic.Linarith

namespace SharpFlow.Elimination
variable {A K : Type} [Field K] [DecidableEq K]

/-- The dense implementation evaluates a pivot by one field division and,
    for each coordinate, one multiplication and one subtraction. We charge
    for scanning even the coordinates after the first nonzero entry.
    These are scalar operations, assuming dense intermediate rows. -/
def setup (cs : List A) : List (A → K) → ℕ
  | [] => 0
  | _::rs => setup cs rs + (compile cs rs).length * (2*cs.length+1) + cs.length

theorem setup_bound (cs : List A) (rs : List (A → K)) :
    setup cs rs ≤ rs.length^2 * (2*cs.length+1) := by
  induction rs with
  | nil => simp [setup]
  | cons r rs ih =>
    rw [setup,List.length_cons]
    have h := Nat.mul_le_mul_right (2*cs.length+1) (pivot_count cs rs)
    nlinarith [Nat.zero_le (rs.length*cs.length)]

/-- A final application includes the subtraction of the residual. -/
theorem one_input (cs : List A) (rs : List (A → K)) :
    setup cs rs + (compile cs rs).length * (2*cs.length+1) + cs.length ≤
      (rs.length+1)^2 * (2*cs.length+1) := by
  have h := Nat.mul_le_mul_right (2*cs.length+1) (pivot_count cs rs)
  nlinarith [setup_bound cs rs,Nat.zero_le (rs.length*cs.length)]

end SharpFlow.Elimination

namespace SharpFlow.Tests
open FlowShop.Game Elimination
variable {E X Y H S I J : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [Fintype J]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)

/-- The lists need not be independent and may contain duplicates. -/
structure Rows where
  coords : List (Option (Slot B.o))
  full : ∀ i, i ∈ coords
  rows : Seed (ZMod (t+1)) J → E → List (Row (ZMod (t+1)) (Slot B.o))
  valid : ∀ u e r, r ∈ rows u e ↔ Equation B.o (B.C (G.left e)) (B.idx e) u r

namespace Rows
variable {G B} (d : Rows G B)

theorem inside (u e) : ∀ r ∈ d.rows u e, r ∈ space G B u e :=
  fun r h => Submodule.subset_span ((d.valid u e r).mp h)

def packRow : Start G B →ₗ[ZMod (t+1)] Row (ZMod (t+1)) (Slot B.o) where
  toFun x i := match i with | none => x.1 | some j => x.2 j
  map_add' := by intro x y; funext i; cases i <;> rfl
  map_smul' := by intro c x; funext i; cases i <;> rfl

noncomputable def linearTest (u e) : Start G B →+ space G B u e :=
  ((project d.coords (space G B u e) (d.rows u e) (d.inside u e)).comp
    (packRow (G:=G) (B:=B))).toAddMonoidHom

theorem onto (u e) : Function.Surjective (d.linearTest u e) := by
  have span : space G B u e ≤ Submodule.span (ZMod (t+1)) {r | r ∈ d.rows u e} := by
    apply Submodule.span_le.mpr
    exact fun r h => Submodule.subset_span ((d.valid u e r).mpr h)
  intro y
  obtain ⟨x,h⟩ := Elimination.onto d.coords d.full _ _ (d.inside u e) span y
  let z : Start G B := (x none,fun i => x (some i))
  have eq : packRow (G:=G) (B:=B) z = x := by funext i; cases i <;> rfl
  refine ⟨z,?_⟩
  change project d.coords _ _ (d.inside u e) (packRow (G:=G) (B:=B) z) = _
  rw [eq,h]

end Rows
end SharpFlow.Tests
#print axioms SharpFlow.Tests.Rows.onto
#print axioms SharpFlow.Elimination.one_input
