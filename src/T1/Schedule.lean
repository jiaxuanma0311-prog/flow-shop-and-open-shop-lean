import T1.Batches

namespace FinalT1.Shop
open Finset
variable (s : Shop) (e z : s.Op → ℕ)

def level (v : ℕ) := (s.slots e z).filter (fun t => t.2 = v)

/-- Lemma 1, number of nonempty batches of one nominal length. -/
theorem level_count
    (cap : ∀ i, z i ≤ 160*s.m) (dvd : ∀ i, 2^e i ∣ z i)
    (pow : ∀ i, 2^e i ≤ 2*s.m) (v : ℕ) (hv : v ∈ univ.image e) :
    (s.level e z v).card * 2^v ≤ 162*s.m := by
  have info (t : ℕ × ℕ) (ht : t ∈ s.level e z v) : t.1 ≤ 160*s.m ∧ 2^v ∣ t.1 ∧ t.2 = v := by
    obtain ⟨ht,eq⟩ := mem_filter.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [←eq]
    exact ⟨cap i,dvd i,rfl⟩
  have size : (s.level e z v).card ≤ 160*s.m / 2^v + 1 := by
    rw [←card_range (160*s.m / 2^v + 1)]
    apply card_le_card_of_injOn (fun t => t.1 / 2^v)
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (info t ht).1))
    · intro t ht u hu eq
      have a := info t ht
      have b := info u hu
      exact Prod.ext ((Nat.div_mul_cancel a.2.1).symm.trans
        ((congrArg (fun x => x * 2^v) eq).trans (Nat.div_mul_cancel b.2.1)))
        (a.2.2.trans b.2.2.symm)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  apply (Nat.mul_le_mul_right _ size).trans
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self (160*s.m) (2^e i)
  have := pow i
  omega

theorem class_budget (K : ℕ)
    (cap : ∀ i, z i ≤ 160*s.m) (dvd : ∀ i, 2^e i ∣ z i)
    (pow : ∀ i, 2^e i ≤ 2*s.m)
    (batch : ∀ a u v : ℕ, (∑ i ∈ (s.machines a).filter (fun i => z i = u ∧ e i = v),
      s.p i.val) * s.m ≤ K*s.B*2^v)
    (v : ℕ) (hv : v ∈ univ.image e) :
    (∑ t ∈ s.level e z v, s.duration e z t) ≤ 162*K*s.B := by
  have pos : 0 < s.m := by have := s.hm; omega
  have pay (t : ℕ × ℕ) (ht : t ∈ s.level e z v) : s.duration e z t * s.m ≤ K*s.B*2^v := by
    rw [← Nat.le_div_iff_mul_le pos,duration,Finset.sup_le_iff]
    intro a _
    rw [Nat.le_div_iff_mul_le pos,← (mem_filter.mp ht).2]
    exact batch a t.1 t.2
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ t ∈ s.level e z v, s.duration e z t * s.m := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ s.level e z v, K*s.B*2^v := sum_le_sum pay
    _ = (s.level e z v).card * 2^v * (K*s.B) := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ 162*s.m * (K*s.B) := Nat.mul_le_mul_right _ (s.level_count e z cap dvd pow v hv)
    _ = _ := by ring

/-- Step 4, with a single integral schedule restored on the full input. -/
theorem schedule (K : ℕ)
    (route : ∀ i k : s.Op, i.val < k.val → s.job i.val = s.job k.val → z i < z k)
    (cap : ∀ i, z i ≤ 160*s.m) (dvd : ∀ i, 2^e i ∣ z i)
    (pow : ∀ i, 2^e i ≤ 2*s.m)
    (batch : ∀ a u v : ℕ, (∑ i ∈ (s.machines a).filter (fun i => z i = u ∧ e i = v),
      s.p i.val) * s.m ≤ K*s.B*2^v) :
    s.Feasible (fun i => (s.start e z i : ℝ)) (s.span e z) ∧
    s.span e z ≤ 162*K*s.B*(univ.image e).card := by
  refine ⟨s.integral e z route,?_⟩
  have maps (t : ℕ × ℕ) (ht : t ∈ s.slots e z) : t.2 ∈ univ.image e := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ hi
  calc
    _ = ∑ v ∈ univ.image e, ∑ t ∈ s.level e z v, s.duration e z t :=
      (sum_fiberwise_of_maps_to maps (s.duration e z)).symm
    _ ≤ ∑ _ ∈ univ.image e, 162*K*s.B := sum_le_sum (s.class_budget e z K cap dvd pow batch)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end FinalT1.Shop
