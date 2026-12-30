import T1.Round
namespace FinalT1.Shop
open Finset
variable (s : Shop)

theorem mac_inj (j : ℕ) : Set.InjOn (fun i : s.Op => s.mac i.val) (s.jobs j : Set s.Op) := by
  intro i hi k hk eq
  exact Subtype.ext (s.uniq _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) eq)

theorem used_sub (j : ℕ) :
    (s.jobs j).image (fun i => s.mac i.val) ⊆ range s.m := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (s.hi i.val)

theorem jobs_size (j : ℕ) : (s.jobs j).card ≤ s.m := by
  have t := card_le_card (s.used_sub j)
  rwa [card_image_of_injOn (s.mac_inj j), card_range] at t

theorem entry_at {j : ℕ} {i : s.Op} (hi : i ∈ s.jobs j) :
    s.entry j (s.mac i.val) = s.p i.val := by
  rw [entry,sum_eq_single_of_mem i hi]
  · simp
  · intro k hk ne
    exact if_neg (fun e => ne (s.mac_inj j hk hi e))

theorem entry_missing {j a : ℕ} (h : a ∉ (s.jobs j).image (fun i => s.mac i.val)) :
    s.entry j a = 0 := by
  apply sum_eq_zero
  intro i hi
  exact if_neg (fun eq => h (mem_image.mpr ⟨i,hi,eq⟩))

theorem matrix_job (j : ℕ) : ∑ a ∈ range s.m, s.entry j a = ∑ i ∈ s.jobs j, s.p i.val := by
  unfold entry
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [s.hi i.val]

theorem least_load (j : ℕ) : s.least j * s.m ≤ s.B := by
  apply le_trans _ (s.job_le j)
  rw [← s.matrix_job]
  have le : ∑ _ ∈ range s.m, s.least j ≤ ∑ a ∈ range s.m, s.entry j a :=
    sum_le_sum (fun a ha => inf'_le (s.entry j) ha)
  simpa [mul_comm] using le

theorem least_sparse (j : ℕ) :
    s.least j = if full : (s.jobs j).card = s.m then
      (s.jobs j).inf' (card_pos.mp (by rw [full]; have := s.hm; omega)) (fun i => s.p i.val)
      else 0 := by
  have eq := card_image_of_injOn (s.mac_inj j)
  split
  next full =>
    have all' : (s.jobs j).image (fun i => s.mac i.val) = range s.m :=
      eq_of_subset_of_card_le (s.used_sub j) (by rw [eq, full, card_range])
    apply le_antisymm
    · apply le_inf'
      intro i hi
      rw [← s.entry_at hi]
      exact inf'_le _ (mem_range.mpr (s.hi i.val))
    · apply le_inf'
      intro a ha
      rw [← all'] at ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [s.entry_at hi]
      exact inf'_le _ hi
  next short =>
    have some : ¬ range s.m ⊆ (s.jobs j).image (fun i => s.mac i.val) := by
      intro incl
      have low := card_le_card incl
      rw [eq,card_range] at low
      exact short (le_antisymm (s.jobs_size j) low)
    obtain ⟨a,ha,no⟩ := not_subset.mp some
    have bound : s.least j ≤ s.entry j a := inf'_le _ ha
    rw [s.entry_missing no] at bound
    exact Nat.eq_zero_of_le_zero bound

theorem longs_card (j : ℕ) :
    (s.longs j).card = ((s.jobs j).filter (fun i => s.least j < s.p i.val)).card := by
  let pos := (s.jobs j).filter (fun i => s.least j < s.p i.val)
  have eq : s.longs j = pos.image (fun i => s.mac i.val) := by
    ext a
    constructor
    · intro ha
      have in' : a ∈ (s.jobs j).image (fun i => s.mac i.val) := by
        by_contra miss
        have h := (mem_filter.mp ha).2
        rw [s.entry_missing miss] at h
        omega
      obtain ⟨i,hi,rfl⟩ := mem_image.mp in'
      have h := (mem_filter.mp ha).2
      rw [s.entry_at hi] at h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hij,hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (s.hi i.val),by rw [s.entry_at hij]; exact hl⟩
  rw [eq]
  exact card_image_of_injOn ((s.mac_inj j).mono (by intro x hx; exact (mem_filter.mp hx).1))

theorem r_lt : s.r < s.m := by
  have le : s.r ≤ s.m - 1 := by
    apply Finset.sup_le
    intro j _
    have nn : (range s.m).Nonempty := nonempty_range_iff.mpr (by have := s.hm; omega)
    obtain ⟨a,ha,eq⟩ := exists_mem_eq_inf' nn (s.entry j)
    have no : a ∉ s.longs j := fun h => (ne_of_lt (mem_filter.mp h).2) eq
    have sub : s.longs j ⊆ (range s.m).erase a := by
      intro t ht
      exact mem_erase.mpr ⟨fun e => no (e ▸ ht), (mem_filter.mp ht).1⟩
    simpa [card_erase_of_mem ha] using card_le_card sub
  have := s.hm
  omega

theorem ell_spec : 2^s.ell * (s.r+1) ≤ s.m ∧ s.m < 2^(s.ell+1) * (s.r+1) := by
  have pos : 0 < s.m / (s.r+1) :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by have := s.r_lt; omega)
  exact ⟨(Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self _ pos.ne'),
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by decide) _)⟩

theorem long_bound (j : ℕ) :
    ((s.jobs j).filter (fun i => s.B < s.p i.val*s.m)).card ≤ s.r := by
  by_cases inside : j < s.n
  · have lim : (s.longs j).card ≤ s.r :=
      le_sup (f := fun t => (s.longs t).card) (mem_range.mpr inside)
    rw [s.longs_card j] at lim
    apply le_trans _ lim
    apply card_le_card
    intro i hi
    obtain ⟨job,large⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨job, lt_of_not_ge fun h => (not_le_of_gt large)
      ((Nat.mul_le_mul_right _ h).trans (s.least_load j))⟩
  · have none : s.jobs j = ∅ := by
      ext i
      simp [jobs, ne_of_lt ((s.hj i.val).trans_le (le_of_not_gt inside))]
    simp [none]
end FinalT1.Shop

