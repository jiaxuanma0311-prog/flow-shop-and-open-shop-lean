import T4.Extract
import T4.PadReal
import T4.Output
import Mathlib.Tactic.NormNum

namespace FinalT4

theorem balanced_edges {D : Type} [Fintype D] {P : D → D → Nat} (h : Balanced P) :
    (∑ i, deg (P i)) ≤ 4 * Fintype.card D := by
  classical
  change (∑ i ∈ (Finset.univ : Finset D), deg (P i)) ≤ 4 * (Finset.univ : Finset D).card
  induction (Finset.univ : Finset D) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha,Finset.card_insert_of_not_mem ha]
    have := (h.row a).2
    omega

variable {n m : Nat} (f : Formula (Fin n) (Fin m))

theorem output_balanced : Balanced (output f) := pad_balanced (valid_raw (transform f))

theorem yes_int (hs : SAT f) : Best (output f) 6 := by
  letI : Nonempty (Fin m ⊕ Option (Fin n)) := ⟨.inr none⟩
  exact pad_best (by decide) (six_raw (transform f) ((transform_iff f).mpr hs))

theorem no_int (hs : ¬SAT f) : Best (output f) 8 :=
  pad_best (by decide) (eight_raw (transform f) (fun h => hs ((transform_iff f).mp h)))

theorem yes_real (hs : SAT f) : RealBest (output f) 6 := by
  simpa using real_best (by decide) (yes_int f hs)

theorem no_real (hs : ¬SAT f) : RealBest (output f) 8 := by
  simpa using real_best (by decide) (no_int f hs)

theorem gap_iff : RealBest (output f) 6 ↔ SAT f := by
  refine ⟨fun h => ?_,yes_real f⟩
  by_contra hs
  have hu := (no_real f hs).2 6 h.1
  exact (by norm_num : ¬(8:ℝ) ≤ 6) hu

theorem gap_no_iff : RealBest (output f) 8 ↔ ¬SAT f := by
  refine ⟨fun h hs => ?_,no_real f⟩
  have hu := h.2 6 (yes_real f hs).1
  exact (by norm_num : ¬(8:ℝ) ≤ 6) hu

/-- The actual dense matrix, not just the positive-edge subgraph. -/
theorem theorem4 :
    Fintype.card (Index f) = 9*m + 951*n + 9 ∧
    (Used f → Fintype.card (Index f) ≤ 978*n + 9) ∧
    Balanced (output f) ∧
    (∑ i, deg (output f i)) ≤ 4 * Fintype.card (Index f) ∧
    (compileSAT f).1 = dense (output f) ∧
    (compileSAT f).2 ≤ 10^14 * (m+n+1)^4 ∧
    (RealBest (output f) 6 ↔ SAT f) ∧
    (RealBest (output f) 8 ↔ ¬SAT f) :=
  ⟨dimension f,dimension_used f,output_balanced f,balanced_edges (output_balanced f),
    compile_eq f,compile_cost f,gap_iff f,gap_no_iff f⟩

end FinalT4
