import PadPrefix
namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option exponentiation.threshold 10000

def widths (m : ℕ) := (List.range (Prime.slots m)).map CheckWork.numX
def covers (f : Bits → Bool) :=
  ∀ F : Formula, ∀ x v : Bits, ∀ k : ℕ, ∀ w : Bits,
    let r := F.input x v k
    Good (Prime.row r.length) w →
    (f (word false r.length [] (r ++ w)) = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true)

def ask (f : Bits → Bool) (F : Formula) (x : Bits) (t : List Bits) (v : Bits) (k : ℕ) :=
  let r := F.input x v k
  f (word false r.length [] (r ++ t[Prime.row r.length]?.getD []))

def decideSAT (f : Bits → Bool) (F : Formula) (x : Bits) (n : ℕ) :=
  search (F.sat x) n ((tuples (widths (F.q x.length n 0))).map (ask f F x))

theorem simultaneous (m : ℕ) : ∃ t ∈ tuples (widths m),
    ∀ q ≤ m, Good (Prime.row q) (t[Prime.row q]?.getD []) := by
  have h (i : ℕ) (hi : i < (widths m).length) :
      ∃ w ∈ allBits ((widths m)[i]?.getD 0), Good i w := by
    simp only [widths,List.length_map,List.length_range] at hi
    have eq : (widths m)[i]?.getD 0 = CheckWork.numX i := by
      simp [widths,List.getElem?_range,hi]
    obtain ⟨w,g⟩ := exists_table i
    rw [eq]
    exact ⟨w,(allBits_mem _).mpr g.1,g⟩
  obtain ⟨t,ht,ok⟩ := tuple_exists (widths m) Good h
  exact ⟨t,ht,fun q hq => ok _ (by simpa [widths] using Prime.fits m q hq)⟩

theorem correct {f : Bits → Bool} (spec : covers f) (F : Formula) (x : Bits) (n : ℕ) :
    decideSAT f F x n = true ↔ ∃ w : Bits, w.length = n ∧ F.sat x w = true := by
  apply search_correct
  obtain ⟨t,ht,good⟩ := simultaneous (F.q x.length n 0)
  refine ⟨ask f F x t,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
  intro v k h
  have le : (F.input x v k).length ≤ F.q x.length n 0 := by
    rw [input_length,h]
    simp only [Formula.q,Nat.sub_zero]
    exact Nat.sub_le _ _
  exact spec F x v k _ (good _ le)

theorem tuple_bound (m r : ℕ) (le : m ≤ 2^r) :
    (tuples (widths m)).length ≤ 2^((r+2)^(2+3*2641)) := by
  rw [tuples_length]
  apply Nat.pow_le_pow_right (by decide)
  have b := Prime.slot_budget _ _ le
  have y : ∀ i ∈ List.range (Prime.slots m), CheckWork.numX i ≤ ((r+2)^3)^2641 := by
    intro i hi
    have := List.mem_range.mp hi
    have ub : i+2 ≤ (r+2)^3 := by nlinarith [Nat.zero_le (r^2),Nat.zero_le (r^3)]
    exact (available_bits i).1.trans (Nat.pow_le_pow_left ub _)
  rw [pow_add,pow_mul]
  unfold widths
  have z := ((List.range (Prime.slots m)).map CheckWork.numX).sum_le_card_nsmul
    (((r+2)^3)^2641) (by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact y i hi)
  rw [List.length_map,List.length_range,smul_eq_mul] at z
  exact z.trans (Nat.mul_le_mul_right _ b)

end SharpFlow.Advice.Eliminate.Wiring.Padding
