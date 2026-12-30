import PaperLink.FlowInput
import PaperLink.Upper
import WholeSchedule
import T1.Sparse

namespace PaperLink.Flow
open Finset FlowShop.Balance

private theorem entry_of_visit (s : FinalT1.Shop) (a : Fin s.N) :
    s.entry (s.job a) (s.mac a) = s.p a := by
  rcases Nat.eq_zero_or_pos (s.p a) with h | h
  · rw [h]
    apply s.entry_missing
    intro mem
    obtain ⟨i,hi,e⟩ := mem_image.mp mem
    have he : i.val = a := s.uniq _ _ (mem_filter.mp hi).2 e
    exact i.property.ne' ((congrArg s.p he).trans h)
  · exact s.entry_at (i := ⟨a,h⟩) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

variable {m n : ℕ} (p : Matrix) (hm : 2 ≤ m) (hn : 1 ≤ n)

theorem entry_eq {i j : ℕ} (hi : i < m) (hj : j < n) :
    (input p hm hn).entry j i = p i j := by
  have eq := entry_of_visit (input p hm hn) (cell (⟨i,hi⟩ : Fin m) (⟨j,hj⟩ : Fin n))
  simpa only [input_job_cell,input_mac_cell,input_p_cell] using eq

def full (data : Matrix) (hmach : 2 ≤ m) (jobs : ℕ) : FlowShop.Compression.Shop :=
  ⟨m,jobs,lt_of_lt_of_le (by decide : 0 < 2) hmach,data⟩

theorem height_eq :
    (input p hm hn).h = (FlowShop.Whole.heights (full p hm n)).card := by
  change ((range n).biUnion (fun j => (range m).image ((input p hm hn).entry j))).card =
    ((range n).biUnion (fun j => (range m).image (fun i => p i j))).card
  apply congrArg Finset.card
  apply Finset.biUnion_congr rfl
  intro j hj
  apply Finset.image_congr
  intro i hi
  exact entry_eq p hm hn (mem_range.mp hi) (mem_range.mp hj)

theorem variation_eq :
    (input p hm hn).r = FlowShop.Compression.r (full p hm n) := by
  apply Finset.sup_congr (s₁ := range n) rfl
  intro j hj
  have same (i : ℕ) (hi : i ∈ range m) :=
    entry_eq p hm hn (mem_range.mp hi) (mem_range.mp hj)
  have least : (input p hm hn).least j = FlowShop.Compression.least (full p hm n) j := by
    apply Finset.inf'_congr _ rfl
    exact same
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  change ((input p hm hn).least j < (input p hm hn).entry j i) ↔
    FlowShop.Compression.least (full p hm n) j < p i j
  rw [least,same i hi]

end PaperLink.Flow
