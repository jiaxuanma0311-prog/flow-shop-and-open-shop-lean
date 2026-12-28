import JointAppendixComplete
namespace SharpFlow.Advice.Eliminate
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Orders Joint.Table
open Traversal Literature Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
theorem increasing_paths (graph : FHYGraph) :
    ∃ d : ℕ, 6 ≤ d ∧ ∀ (b i : ℕ) (hb : 26 ≤ b), CutoffA b ≤ i+2 →
    ∃ w : Bits, w.length = (shapeFor i (by omega : 2 ≤ b)).bits ∧
    (¬ ∃ y : Bits, y.length = (shapeFor i (by omega : 2 ≤ b)).proofBits ∧
      (shapeFor i (by omega : 2 ≤ b)).check w y = true) ∧
    ∃ R : Raw (i+2) (2^(D b (i+2))) (Traversal.Ω b (i+2)),
      Ready (by omega : 2 ≤ b) (by omega) R ∧ Claims R ∧ EntropyFor R ∧
      Fintype.card (Traversal.Ω b (i+2)) ≤ 2^((1+2*depthFactor (2^b)+
        2*(depthFactor (2^b)+1)*(b+793+1000))*(i+2)) ∧
      ∀ e, e < i+2 → Window.PathBound (R.family.path e) 1 d (2^(D b (i+2))) (i+2) := by
  obtain ⟨d,six,h⟩ := appendix_A graph
  refine ⟨d,six,?_⟩
  intro b i hb big
  have le : 2 ≤ b := by omega
  obtain ⟨w,len,clean,ready⟩ := (shapeFor i le).encoded_good
  have check := ((shapeFor i le).check_complete w).mpr ⟨clean,ready⟩
  exact ⟨w,len,check,h b i hb big w check⟩
end
end SharpFlow.Advice.Eliminate
