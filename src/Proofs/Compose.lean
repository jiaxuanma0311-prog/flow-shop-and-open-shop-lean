import Independent

/-! Combining batches with integral local starts (Sections 1 and 2).
Rectangular matrices use machine and job counts m and n. -/
namespace FlowShop.Compose
open FlowShop.Balance FlowShop.Independent

structure Schedule (p s : Matrix) (m n C : Nat) : Prop where
  cap : ∀ i j, i < m → j < n → s i j+p i j ≤ C
  route : ∀ i k j, i < k → k < m → j < n → s i j+p i j ≤ s k j
  mutex : ∀ i j l, i < m → j < l → l < n → 0 < p i j → 0 < p i l →
    s i j+p i j ≤ s i l ∨ s i l+p i l ≤ s i j

structure PositiveOnly (p s : Matrix) (m n C : Nat) : Prop where
  cap : ∀ i j, i < m → j < n → 0 < p i j → s i j+p i j ≤ C
  route : ∀ i k j, i < k → k < m → j < n → 0 < p i j → 0 < p k j →
    s i j+p i j ≤ s k j
  mutex : ∀ i j l, i < m → j < l → l < n → 0 < p i j → 0 < p i l →
    s i j+p i j ≤ s i l ∨ s i l+p i l ≤ s i j

def past (p s : Matrix) (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if 0 < p i j then max (past p s j i) (s i j+p i j) else past p s j i

def restore (p s : Matrix) : Matrix :=
  fun i j => if 0 < p i j then s i j else past p s j i

variable {p s : Matrix} {m n C : Nat}

theorem past_bound {j k t : Nat}
    (h : ∀ i, i < k → 0 < p i j → s i j+p i j ≤ t) : past p s j k ≤ t := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have pre := ih fun i hi => h i (by omega)
    rw [past]
    split
    · exact Nat.max_le.mpr ⟨pre,h k (by omega) (by assumption)⟩
    · exact pre

theorem past_mono (p s : Matrix) (j : Nat) {i k : Nat} (le : i ≤ k) :
    past p s j i ≤ past p s j k := by
  induction k with
  | zero => have h : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ k ih =>
    by_cases eq : i = k+1
    · rw [eq]; exact Nat.le_refl _
    have h := ih (by omega)
    rw [past]
    split <;> omega

theorem restore_zero (h : PositiveOnly p s m n C) :
    Schedule p (restore p s) m n C := by
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj
    unfold restore
    split
    · exact h.cap i j hi hj (by assumption)
    · have bound : past p s j i ≤ C := past_bound fun k hk => h.cap k j (by omega) hj
      omega
  · intro i k j hik hk hj
    have left : restore p s i j + p i j ≤ past p s j (i+1) := by
      unfold restore
      rw [past]
      split <;> omega
    have right : past p s j k ≤ restore p s k j := by
      unfold restore
      split
      · exact past_bound fun u hu hp => h.route u k j hu hk hj hp (by assumption)
      · exact Nat.le_refl _
    exact Nat.le_trans left (Nat.le_trans (past_mono p s j hik) right)
  · intro i j l hi hj hl hp hq
    simp only [restore,if_pos hp,if_pos hq]
    exact h.mutex i j l hi hj hl hp hq

/-- Stages are ordered serial phases. Different machine groups in one
phase run concurrently. Only positive operations carry phase data. -/
structure Phases (p : Matrix) (m n N : Nat) where
  len : Nat → Nat
  stage : Matrix
  localStart : Matrix
  valid : ∀ i j, i < m → j < n → 0 < p i j → stage i j < N
  cap : ∀ i j, i < m → j < n → 0 < p i j → localStart i j+p i j ≤ len (stage i j)
  route : ∀ i k j, i < k → k < m → j < n → 0 < p i j → 0 < p k j →
    stage i j < stage k j ∨
      (stage i j = stage k j ∧ localStart i j+p i j ≤ localStart k j)
  mutex : ∀ i j l, i < m → j < l → l < n → 0 < p i j → 0 < p i l →
    stage i j = stage i l →
      localStart i j+p i j ≤ localStart i l ∨ localStart i l+p i l ≤ localStart i j

variable {N : Nat} (B : Phases p m n N)

def start : Matrix :=
  fun i j => total B.len (B.stage i j) + B.localStart i j

theorem stage_end {i j k : Nat} (hi : i < m) (hj : j < n) (hp : 0 < p i j)
    (lt : B.stage i j < k) : start B i j + p i j ≤ total B.len k := by
  have := B.cap i j hi hj hp
  have := prefix_end B.len lt
  unfold start
  omega

theorem compose :
    Schedule p (restore p (start B)) m n (total B.len N) := by
  apply restore_zero
  refine ⟨fun i j hi hj hp => stage_end B hi hj hp (B.valid i j hi hj hp),?_,?_⟩
  · intro i k j hik hk hj hp hq
    rcases B.route i k j hik hk hj hp hq with lt | ⟨eq,hs⟩
    · exact Nat.le_trans (stage_end B (by omega) hj hp lt) (Nat.le_add_right _ _)
    · unfold start
      rw [eq]
      omega
  · intro i j l hi hjl hl hp hq
    have hj : j < n := by omega
    rcases Nat.lt_trichotomy (B.stage i j) (B.stage i l) with lt | eq | gt
    · exact Or.inl (Nat.le_trans (stage_end B hi hj hp lt) (Nat.le_add_right _ _))
    · have := B.mutex i j l hi hjl hl hp hq eq
      unfold start
      rw [eq]
      omega
    · exact Or.inr (Nat.le_trans (stage_end B hi hl hq gt) (Nat.le_add_right _ _))

theorem capacity {p s : Nat → Nat} {n C : Nat}
    (cap : ∀ i, i < n → s i+p i ≤ C)
    (apart : ∀ i j, i < j → j < n → 0 < p i → 0 < p j →
      s i+p i ≤ s j ∨ s j+p j ≤ s i) : total p n ≤ C := by
  let busy := fun i t => s i ≤ t ∧ t < s i+p i
  let w := fun i t => bit (busy i t)
  have enough : total p n ≤ total (fun i => total (w i) C) n := by
    apply tot_le
    intro i hi
    apply Nat.le_trans _ (subrange (w i) (cap i hi))
    have eq : total (fun _ => 1) (p i) = p i := by rw [tot_const,Nat.mul_one]
    apply Nat.le_trans (Nat.le_of_eq eq.symm)
    apply tot_le
    intro t ht
    exact Nat.le_of_eq (yes (p:=busy i (s i+t)) (by unfold busy; omega)).symm
  rw [sum_swap w] at enough
  apply Nat.le_trans enough
  have eq : total (fun _ => 1) C = C := by rw [tot_const,Nat.mul_one]
  apply Nat.le_trans _ (Nat.le_of_eq eq)
  apply tot_le
  intro t _
  have unique : ∀ i j, i < n → j < n → busy i t → busy j t → i = j := by
    intro i j hi hj bi bj
    unfold busy at bi bj
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · have := apart i j lt hj (by omega) (by omega); omega
    · exact eq
    · have := apart j i gt hi (by omega) (by omega); omega
  apply Nat.le_trans (at_most_one (fun i => busy i t) unique)
  dsimp only
  unfold bit
  split <;> omega

theorem load_lower (h : Schedule p s m n C) :
    (∀ i, i < m → row p n i ≤ C) ∧ (∀ j, j < n → col p m j ≤ C) := by
  constructor
  · intro i hi
    exact capacity (s:=s i) (fun j hj => h.cap i j hi hj) (h.mutex i · · hi)
  · intro j hj
    exact capacity (s:=fun i => s i j) (fun i hi => h.cap i j hi hj)
      (fun i k hik hk _ _ => Or.inl (h.route i k j hik hk hj))

/-- For any upper estimate on total phase duration in terms of an actual
maximum row or column, the same factor holds against every integer schedule. -/
theorem compare {L factor : Nat}
    (maximal : (∃ i, i < m ∧ row p n i = L) ∨ (∃ j, j < n ∧ col p m j = L))
    (bound : total B.len N ≤ factor * L) (other : Schedule p s m n C) :
    Schedule p (restore p (start B)) m n (total B.len N) ∧ total B.len N ≤ factor*C := by
  refine ⟨compose B, Nat.le_trans bound (Nat.mul_le_mul_left _ ?_)⟩
  rcases maximal with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
  · exact (load_lower other).1 i hi
  · exact (load_lower other).2 j hj

end FlowShop.Compose
