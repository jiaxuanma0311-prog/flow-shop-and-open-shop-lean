import GapGameApplyFHY
import JointGap
namespace SharpFlow.Advice.Eliminate.Closing.FromSAT
open FlowShop.Game.Projection.Bundle.Apply Traversal Literature
noncomputable section
/-- The external decodable PCP, the spectral graph and the value
bound suffice for the numerical gap. Gap separates the uniform program
obligation from the per-instance reduction. -/
theorem numerical_gap (graphs : FHYGraph) (ds : DS14) (decoder : ∃ p, FHY p) :
    ∃ (p : Parameters) (a z d : ℕ), p.Fits a ∧ z = 1024*a ∧ Fits 501 100 d ∧ Gap p a z d := by
  obtain ⟨p,dec⟩ := decoder
  exact ⟨p,gap graphs ds dec.checked⟩
end
end SharpFlow.Advice.Eliminate.Closing.FromSAT
