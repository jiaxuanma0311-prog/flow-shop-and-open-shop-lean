import RouteEngine
import JointCircuit
namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection Traversal
noncomputable section
variable {a h z c d L : ℕ} {B H : ℝ} (s : Sources a h z B H)
  (fit : Fits B H d) {A : Algorithm} {j : Scale}

/-- The old arbitrary-complement generator and array elimination can
    give different matrices. Only the Boolean decisions are compared,
    and only under the approximation hypothesis. -/
theorem MatrixPlan.agrees {F : Formula} {x v w : Bits} {k cost : ℕ}
    {result : Algorithm → Bool}
    (ok : clear (F.input x v k).length w)
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d))
    (r : MatrixPlan (s.cutoff L) L a h z d F x v k result cost) :
    result A = s.query fit L F x v k w ok A := by
  have h₁ := ((r.run fit.1 quality).reply).correct
  have h₂ : s.query fit L F x v k w ok A = true ↔
      ∃ u : Bits, u.length = k ∧ F.sat x (v++u) = true :=
    decides (Classical.choose_spec (s.test (L:=L) fit F x v k w ok) A) fit quality
  exact Bool.eq_iff_iff.mpr (h₁.trans h₂.symm)

/-- This conversion lets a circuit realization target *any* of the
    verified elimination plans, without implementing a choice of a
    complement. The two source circuits and their costs are still inputs. -/
def Sources.from_matrix
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d))
    (body decision : ℕ → Net Port)
    (compare : ∀ i, (shapeFor i (by decide : 2 ≤ 26)).Core (body i))
    (body_cost : ∀ i, (body i).size ≤ (i+2)^c)
    (decision_cost : ∀ q, (decision q).size ≤ (q+2)^c)
    (realize : ∀ (F : Formula) (x v : Bits) (k : ℕ) (w : Bits),
      w.length = (chosenShape (F.input x v k).length).bits →
      clear (F.input x v k).length w →
      ∃ (result : Algorithm → Bool) (cost : ℕ),
        MatrixPlan (s.cutoff L) L a h z d F x v k result cost ∧
        (decision (F.input x v k).length).run (read [] (F.input x v k ++ w)) = result A) :
    s.Gates fit A L c where
  body := body
  decision := decision
  compare := compare
  body_cost := body_cost
  decision_cost := decision_cost
  realize F x v k w len ok := by
    obtain ⟨_,_,r,e⟩ := realize F x v k w len ok
    exact e.trans (MatrixPlan.agrees s fit ok quality r)

end
end SharpFlow.Advice.Eliminate
#print axioms SharpFlow.Advice.Eliminate.Sources.from_matrix
