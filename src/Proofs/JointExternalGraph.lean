import JointDivergence
namespace SharpFlow.Advice.Eliminate.Literature
open FlowShop.CurrentPaths.Joint.Forest FlowShop.Walk SharpFlow.Tests.Ports
noncomputable section

/-- Fleming, Hopkins and Yoshida (2026), Definition 4.1 and Proposition 4.2.
Only the matrix guarantee is used here. An undirected loop contributes
two to its diagonal entry. The run time is a separate obligation. -/
def FHYGraph : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (d : ℕ), Even d → 6 ≤ d →
    ∃ A : X → X → ℕ, (∀ x y, A x y = A y x) ∧
      (∀ x, Even (A x x)) ∧ (∀ x, ∑ y, A x y = d) ∧
      ∀ g, avg g = 0 → l2 (applyMatrix A d g) ≤ 2*Real.sqrt (2/(d:ℝ))*l2 g

theorem regular (input : FHYGraph) (X : Type) [Fintype X] [Nonempty X]
    (d : ℕ) (even : Even d) (large : 6 ≤ d) :
    ∃ A : X → X → ℕ, Regular A d ∧
      ∀ g, avg g = 0 → l2 (applyMatrix A d g) ≤ 2*Real.sqrt (2/(d:ℝ))*l2 g := by
  obtain ⟨A,sym,_,rows,norm⟩ := input X d even large
  refine ⟨A,⟨rows,?_⟩,norm⟩
  intro i
  exact (Finset.sum_congr rfl (fun j _ => sym j i)).trans (rows i)

theorem fixed_graph (input : FHYGraph) : GraphTheorem := by
  intro X _
  cases isEmpty_or_nonempty X with
  | inl empty =>
    refine ⟨fun _ _ => 0,⟨fun i => isEmptyElim i,fun j => isEmptyElim j⟩,?_⟩
    intro g _
    have eq : applyMatrix (fun _ _ => 0) (2^13) g = g := funext fun i => isEmptyElim i
    rw [eq]
    simp [l2,avg]
  | inr ne =>
    exact regular input X _ (by exact ⟨2^12,by norm_num⟩) (by norm_num)
end
end SharpFlow.Advice.Eliminate.Literature
