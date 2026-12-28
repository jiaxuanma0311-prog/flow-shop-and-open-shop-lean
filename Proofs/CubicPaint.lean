import RunFlowComplete
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

/-- A short piece belongs to only one frame. The existing coloring,
    including repeated load scans in minLoop, can be retained. -/
theorem disjoint_sizes (t : Op s → ℕ) :
    ∑ q ∈ frames t, (piecesOf t q).1.length ≤ s.n*s.m := by
  have len (q : Frame) : (piecesOf t q).1.length = (short t q).card := by
    obtain ⟨e,nd,_,_⟩ := piecesOf_ok t q
    rw [←List.toFinset_card_of_nodup nd,e]
  have sep : Set.PairwiseDisjoint (↑(frames t)) (short t) := by
    intro q _ r _ ne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have a := (mem_filter.mp (mem_filter.mp hu).1).2
    have b := (mem_filter.mp (mem_filter.mp hv).1).2
    exact ne (a.symm.trans b)
  simp_rw [len]
  rw [← Finset.card_biUnion sep]
  exact (card_le_univ _).trans (op_count s)

theorem paint_cubic (t : Op s → ℕ) (hn : 0 < s.n) :
    colorCost t ≤ 10*(s.n*s.m)^3 := by
  let N := s.n*s.m
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have hp : 0 < N := Nat.mul_pos hn s.pos
  have b (q : Frame) : (piecesOf t q).2 + (paintLoop (piecesOf t q).1).2 ≤
      N^2+(piecesOf t q).1.length*(N*(9*N)) := by
    obtain ⟨e,nd,_,le⟩ := piecesOf_ok t q
    have n : (piecesOf t q).1.length ≤ N := by
      rw [← List.toFinset_card_of_nodup nd,e]
      exact (card_le_univ _).trans (op_count s)
    exact Nat.add_le_add le ((paint_loop _ _ n).2.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (by omega))))
  apply le_trans (sum_le_sum (fun q _ => b q))
  rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (frames_le t))
    (Nat.mul_le_mul_right _ (disjoint_sizes t))).trans_eq (by unfold N; ring)

end
end FlowShop.Cubic

