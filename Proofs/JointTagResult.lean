import JointTagDecision
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
open Closing Closing.FromSAT FlowShop.Game.Projection.Bundle.Apply Traversal
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3600
variable {S : Format} {C : ℕ → Net Port} {action : Bits → Bool} {p : Parameters}
  {a z d L k r : ℕ} {A : Algorithm} {j : Scale}

def Counted (D : Runner) (e : ℕ) :=
  ∃ s : D.Spec, SourceBounds D e ∧
    (∀ i, D.valid i (D.findTable s i)) ∧
    (∀ t : ℕ, ∃ j, ∀ q, j ≤ q → (D.totalCharge s (D.row q))^t ≤ q) ∧
    (∀ F x v k, D.solve s F x v k = true ↔ ∃ y : Bits,
      y.length = k ∧ F.sat x (v++y) = true) ∧
    ∃ b w : ℕ, ∀ m n : ℕ, ∀ u v t : Cl n → Literal m,
      (Flexible.decideCNF D s u v t = true ↔ Satisfiable u v t) ∧
      Flexible.cnfCharge D s u v t ≤ b*(m+n+1)^w

theorem counted {D : Runner} {e : ℕ} (B : SourceBounds D e) (s : D.Spec) : Counted D e := by
  obtain ⟨t,rows⟩ := B.row
  obtain ⟨b,cnf⟩ := Flexible.cnf_poly s B.budget rows
  exact ⟨s,B,D.findTable_valid s,B.subpower s,D.solve_iff s,b,_,cnf⟩

theorem apply_compiler (bounds : S.bounds k) (size : ∀ m, (C m).size ≤ (m+2)^r)
    (eval : Evaluates C action) (exist : ∀ i, ∃ x, Accepts S action i x)
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d))
    (work : Matches p a z d L A S action) :
    Counted (S.runner C) (exponent k r) :=
  counted (specialised_bounds bounds size) (spec eval exist fit quality work)

end
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
