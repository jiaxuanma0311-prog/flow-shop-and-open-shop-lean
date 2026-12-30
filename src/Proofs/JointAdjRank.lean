import JointAdjacency
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered

/-- Count the strict predecessors of each vertex.  Traversing an
    edge preserves all predecessors and adds the edge's tail. -/
theorem height_of_acyclic (m : ℕ) (EDGE : ℕ → ℕ → Bool)
    (acyclic : Irreflexive (Relation.TransGen (fun i j : Fin m => EDGE i.val j.val = true))) :
    ∃ height : ℕ → ℕ, (∀ i, i < m → height i < m) ∧
      ∀ i j, i < m → j < m → EDGE i j = true → height i < height j := by
  classical
  let E (i j : Fin m) := EDGE i.val j.val = true
  let pred (j : Fin m) := Finset.univ.filter (fun i => Relation.TransGen E i j)
  have missing (i : Fin m) : i ∉ pred i :=
    fun h => acyclic i (Finset.mem_filter.mp h).2
  have small (i : Fin m) : (pred i).card < m := by
    have proper : pred i ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun h => missing i (h (Finset.mem_univ i))⟩
    simpa using Finset.card_lt_card proper
  have increase (i j : Fin m) (h : E i j) : (pred i).card < (pred j).card := by
    apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.tail h⟩
    · intro sub
      exact missing i (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.single h⟩))
  refine ⟨fun i => if h : i < m then (pred ⟨i,h⟩).card else 0,?_,?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact small _
  · intro i j hi hj h
    simp only [dif_pos hi,dif_pos hj]
    exact increase _ _ h

end SharpFlow.Advice.Eliminate.Wiring.Ordered
