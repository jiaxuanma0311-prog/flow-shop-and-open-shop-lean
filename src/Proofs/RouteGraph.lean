import RouteRegular

namespace SharpFlow.Tests.Ports
open Finset FlowShop.Walk
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {d : ℕ}

def applyMatrix (A : X → X → ℕ) (d : ℕ) (g : X → ℝ) (x : X) :=
  (∑ j, (A x j:ℝ) * g j) / d

/-- A permutation for each port, preserving the transition exactly. -/
theorem realize {A : X → X → ℕ} (h : Regular A d) :
    ∃ p : Fin d → Equiv.Perm X,
      transition (fun x k => p k x) = applyMatrix A d := by
  obtain ⟨p,eq⟩ := decompose h
  refine ⟨p,?_⟩
  funext g x
  rw [transition,avg,Fintype.card_fin,applyMatrix]
  simp_rw [eq x,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  simp

/-- Only the matrix conclusion of FHY26 is needed, even when the
    adjacency matrix is given without any port decomposition. -/
theorem from_graph [Nonempty X] {A : X → X → ℕ} (h : Regular A (2^13))
    (norm : ∀ g, avg g = 0 →
      l2 (applyMatrix A (2^13) g) ≤ 2*Real.sqrt (2/((2^13:ℕ):ℝ))*l2 g) :
    ∃ p : Fin (2^13) → Equiv.Perm X,
      transition (fun x k => p k x) = applyMatrix A (2^13) ∧
      Mixing (transition (fun x k => p k x)) (1/32) := by
  obtain ⟨p,e⟩ := realize h
  refine ⟨p,e,mix13 _ (Fintype.card_fin _) ?_⟩
  intro g hg
  rw [Fintype.card_fin,e]
  exact norm _ hg

omit [Fintype X] in
/-- A fixed port string gives a permutation, including when ports repeat. -/
theorem trajectory (p : Fin d → Equiv.Perm X) (t : ℕ) (z : Fin t → Fin d) :
    ∀ i, i ≤ t → ∃ q : Equiv.Perm X, ∀ x,
      Inner.letter (fun a k => p k a) t x z i = q x := by
  induction t with
  | zero =>
    intro i hi
    exact ⟨Equiv.refl _,fun _ => by simp [show i = 0 by omega,Inner.letter]⟩
  | succ t ih =>
    rintro (_|i) hi
    · exact ⟨Equiv.refl _,fun _ => by rw [Inner.letter]; rfl⟩
    obtain ⟨q,h⟩ := ih (fun j => z j.succ) i (by omega)
    exact ⟨(p (z 0)).trans q,fun x => by rw [Inner.letter]; exact h _⟩

end
end SharpFlow.Tests.Ports

