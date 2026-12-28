import BlockMatrix
import BlockSizes

/-! The raw matrix determines all rows, all paths and all block
    reserves. The only external input is the signing theorem. -/
namespace FlowShop.Multiscale
open Finset FlowShop.Compression
noncomputable section

theorem compressed_cost (s : Shop) :
    ∑ j ∈ range (build s).H, Fintype.card ((build s).Col (j+1)) ≤ 20*(s.n*s.m) := by
  have a := (build s).total_columns (valid s)
  rw [Fintype.card_fin] at a
  have h := (D_limits s).2
  have k := (bounds s).2.1
  apply a.trans
  change s.n * (2*D s) ≤ _
  exact (Nat.mul_le_mul_left s.n (show 2*D s ≤ 20*s.m by omega)).trans_eq (by ring)

theorem compressed_rows (s : Shop) (L : ℕ) (t : (build s).Op → ℕ) :
    ((build s).used L t).card ≤ s.n*s.m := by
  simpa only [Fintype.card_fin] using (build s).row_budget (valid s) L t

theorem sparse_batches (s : Shop) (li : Signing) :
    ∃ f, (build s).Certificate ((build s).clk f 0) ∧
      ∀ L, 0 < L → L ≤ (build s).H → (build s).Good f L := by
  obtain ⟨f,good⟩ := (build s).cascade (fun L _ _ => (build s).sparse (valid s) li L)
  exact ⟨f,(build s).certificate_of_rounds (valid s) f good,good⟩

end
end FlowShop.Multiscale
