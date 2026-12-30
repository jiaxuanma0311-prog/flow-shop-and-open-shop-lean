import SegmentTransfer

/-! Size of the compressed input, including the work needed to
    inspect all A colors and all nonzero entries of the supports. -/
namespace FlowShop.Compression
open Finset
noncomputable section

variable {s : Shop} {j : ℕ}

def shorts (s : Shop) (j : ℕ) :=
  ((active s j).filter (fun i => s.p i j = least s j)).image (owner s j)

def rank (s : Shop) (j i : ℕ) := i/A s + prior s j i

theorem recover (s : Shop) (j i k : ℕ) (hi : s.p i j = least s j)
    (hk : s.p k j = least s j) (e : rank s j i = rank s j k) :
    owner s j i = owner s j k := by
  unfold rank at e
  unfold owner
  rw [prior_step s j i,prior_step s j k,hi,hk,if_neg (lt_irrefl _)]
  rcases le_total i k with h|h
  · have a := prior_mono s j h
    have b := Nat.div_le_div_right (c:=A s) h
    omega
  · have a := prior_mono s j h
    have b := Nat.div_le_div_right (c:=A s) h
    omega

theorem short_count (hj : j < s.n) : (shorts s j).card ≤ K s + r s := by
  classical
  have select : ∀ z ∈ shorts s j, ∃ i, i < s.m ∧ s.p i j = least s j ∧ owner s j i = z := by
    intro z hz
    obtain ⟨i,hi,e⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact ⟨i,mem_range.mp (mem_filter.mp ha).1,hb,e⟩
  let pick := fun z => if h : z ∈ shorts s j then (select z h).choose else 0
  have spec (z) (h : z ∈ shorts s j) :
      pick z < s.m ∧ s.p (pick z) j = least s j ∧ owner s j (pick z) = z := by
    simp only [pick,dif_pos h]
    exact (select z h).choose_spec
  apply le_trans _ (card_range (K s + r s)).le
  apply card_le_card_of_injOn (fun z => rank s j (pick z))
  · intro z h
    have hm := (spec z h).1
    have a : prior s j s.m ≤ r s := le_sup (f:=fun k => prior s k s.m) (mem_range.mpr hj)
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (group_lt hm)
      ((prior_mono s j hm.le).trans a))
  · intro z hz x hx e
    obtain ⟨_,a,b⟩ := spec z hz
    obtain ⟨_,c,d⟩ := spec x hx
    exact b.symm.trans ((recover s j _ _ a c e).trans d)

theorem support_count (s : Shop) (j : ℕ) :
    ∑ z ∈ keys s j, (support s j z).card = (active s j).card := by
  simpa only [sum_const,smul_eq_mul,mul_one] using fiber_sum s j (fun _ => 1)

theorem updates (s : Shop) :
    ∑ j ∈ range s.n, ∑ z ∈ keys s j, (support s j z).card ≤ s.n*s.m := by
  have t := sum_le_sum (s:=range s.n) (f:=fun j => (active s j).card)
    (g:=fun _ => s.m) (fun j _ => (card_le_card (filter_subset _ _)).trans (card_range _).le)
  simp only [support_count]
  simpa only [sum_const,card_range,smul_eq_mul] using t

theorem colors (s : Shop) :
    ∑ j ∈ range s.n, (shorts s j).card*A s ≤ s.n*(4*s.m) := by
  have aux (j) (hj : j ∈ range s.n) : (shorts s j).card*A s ≤ 4*s.m := by
    have h := short_count (mem_range.mp hj)
    have l : (shorts s j).card ≤ 2*K s := by unfold K at *; omega
    have u := Nat.mul_le_mul_right (A s) l
    rw [Nat.mul_assoc] at u
    have := (bounds s).2.2.2.2
    omega
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum aux

end
end FlowShop.Compression
