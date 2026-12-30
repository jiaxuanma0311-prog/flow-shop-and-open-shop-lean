import RouteMatchingMain
import JointExternalGraph
namespace SharpFlow.Tests.Ports.Search
open Finset FlowShop.Walk
set_option maxHeartbeats 800000
variable {X : Type} [DecidableEq X]

open SharpFlow.Advice.Eliminate.Literature

/-- The table entry in row k, column i of the indexed construction. -/
theorem entry {n d : ℕ} (A : Matrix (Fin n)) (k : Fin d) (i : Fin n) :
    ((table (List.finRange n) d A).1[k.val]?).bind (fun l => l[i.val]?) =
      some (step (List.finRange n) d A i k) := by
  have e (t : ℕ) (b : Fin t) : (List.finRange t)[b.val]? = some b := by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
    rfl
  simp [table_rows,List.getElem?_map,e]

variable [Fintype X] {xs : List X} {A : Matrix X} {u d : ℕ}

def Input {X : Type} [Fintype X] (A : Matrix X) (d : ℕ) :=
  Regular A d ∧
    ∀ g, avg g = 0 → l2 (applyMatrix A d g) ≤ 2*Real.sqrt (2/(d:ℝ))*l2 g

/-- Existence is used only to obtain the external matrix itself. The
    following transformations take the concrete matrix as their argument. -/
theorem available (input : FHYGraph) (X : Type) [Fintype X] (even : Even d)
    (large : 6 ≤ d) : ∃ A : Matrix X, Input A d := by
  cases isEmpty_or_nonempty X with
  | inl empty =>
    refine ⟨fun _ _ => 0,⟨fun i => isEmptyElim i,fun j => isEmptyElim j⟩,?_⟩
    intro g _
    have eq : applyMatrix (fun _ _ => 0) d g = g := funext fun i => isEmptyElim i
    rw [eq]
    simp [l2,avg]
  | inr ne => exact regular input X d even large

/-- Constant degree, for the two walks in the reduction. -/
theorem fixed (all : ∀ i, i ∈ xs) (h : Input A (2^13)) :
    (table xs (2^13) A).2 ≤ limit xs.length (2^13) ∧
    (∀ k, Function.Bijective (fun x => step xs (2^13) A x k)) ∧
    Spectral (step xs (2^13) A) :=
  ⟨(computed h.1 all).1,bijective _ _ _,spectral h.1 all h.2⟩

/-- Every incoming type at scale T=u^8 can reuse the same algorithm.
    The final two components match LocalData.perm and LocalData.gap. -/
theorem degree (all : ∀ i, i ∈ xs) (hu : 16 ≤ u) (h : Input A (8*(u^8)^2)) :
    let δ := 8*(u^8)^2
    (table xs δ A).2 ≤ limit xs.length δ ∧
    (∀ r, Function.Injective (fun i => step xs δ A i r)) ∧
    ∀ (f : X → ℝ), FlowShop.Game.avg f = 0 →
      FlowShop.Game.avg (fun i => FlowShop.Game.avg (fun r => f (step xs δ A i r)) ^ 2) ≤
        1 / ((u:ℝ)^8)^2 * FlowShop.Game.avg (fun i => f i ^2) := by
  intro δ
  obtain ⟨price,_,eq⟩ := computed h.1 all
  refine ⟨price,fun k => (bijective _ _ _ k).injective,?_⟩
  intro f zero
  cases isEmpty_or_nonempty X with
  | inl empty => simp [FlowShop.Game.avg]
  | inr ne =>
    have up : 0 < (u:ℝ) := by positivity
    have v := h.2 f zero
    change avg (fun i => (transition (step xs (8*(u^8)^2) A) f i)^2) ≤
      1 / ((u:ℝ)^8)^2 * avg (fun i => (f i)^2)
    rw [←square,←square,eq]
    apply (sq_le_sq₀ (by unfold l2;positivity)
      (by unfold l2;positivity)).mpr v |>.trans
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    exact le_of_eq (by field_simp;ring)

end SharpFlow.Tests.Ports.Search

#print axioms SharpFlow.Tests.Ports.Search.fixed
#print axioms SharpFlow.Tests.Ports.Search.degree

