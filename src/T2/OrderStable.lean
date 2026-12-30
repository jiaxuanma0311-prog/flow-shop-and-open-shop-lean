import T2.OrderCore
namespace FinalT2.Order
open SharpFlow FlowShop Finset

variable {m n i j k r U : ℕ} {p ρ : Grid}

/-- Counting predecessors gives a bounded index even for arbitrarily large ranks. -/
def before (n : ℕ) (ρ : Grid) (i j : ℕ) :=
  cnt (fun l => decide (ρ i l < ρ i j)) n

theorem before_lt (hj : j < n) (ρ : Grid) (i : ℕ) : before n ρ i j < n := by
  have all (t : ℕ) : cnt (fun _ => true) t = t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [cnt,ih]
  unfold before
  conv => rhs; rw [←all n]
  exact strictCount (k:=j) (fun _ _ => rfl) (by simp) rfl hj

theorem before_mono (hj : j < n) (lt : ρ i j < ρ i k) :
    before n ρ i j < before n ρ i k := by
  unfold before
  apply strictCount (k:=j) _ (by simp) (by simp [lt]) hj
  intro l hl
  exact decide_eq_true ((of_decide_eq_true hl).trans lt)

def level (n : ℕ) (ρ : Grid) (i j : ℕ) := i*n + before n ρ i j

theorem level_lt (hi : i < m) (hj : j < n) (ρ : Grid) :
    level n ρ i j < m*n := by
  have a := before_lt hj ρ i
  have b := Nat.mul_le_mul_right n (show i+1 ≤ m from hi)
  rw [Nat.succ_mul] at b
  unfold level
  omega

theorem previous (hi : 0 < i) (hj : j < n) (ρ : Grid) :
    level n ρ (i-1) j < level n ρ i j :=
  (level_lt (by omega : i-1 < i) hj ρ).trans_le (Nat.le_add_right _ _)

theorem earlier (hj : j < n) (lt : ρ i j < ρ i k) :
    level n ρ i j < level n ρ i k :=
  Nat.add_lt_add_left (before_mono hj lt) _

theorem stable (p ρ : Grid) (hj : j < n) (ready : level n ρ i j < r) :
    steps n p ρ (r+1) i j = steps n p ρ r i j := by
  induction r generalizing i j with
  | zero => omega
  | succ r ih =>
    change step n p ρ (steps n p ρ (r+1)) i j = step n p ρ (steps n p ρ r) i j
    unfold step
    congr 1
    · by_cases h : i = 0
      · simp [h]
      have low := (previous (by omega : 0 < i) hj ρ).trans_le (Nat.le_of_lt_succ ready)
      rw [ih hj low]
    · apply Finset.sup_congr rfl
      intro l hl
      by_cases lt : ρ i l < ρ i j
      · have h := mem_range.mp hl
        have low := (earlier h lt).trans_le (Nat.le_of_lt_succ ready)
        rw [ih h low]
      · simp [lt]

theorem fixed (p ρ : Grid) (hi : i < m) (hj : j < n) :
    step n p ρ (earliest m n p ρ) i j = earliest m n p ρ i j :=
  stable p ρ hj (level_lt hi hj ρ)

theorem machine (p : Grid) (hi : i < m) (hj : j < n) (hk : k < n)
    (lt : ρ i j < ρ i k) :
    earliest m n p ρ i j + p i j ≤ earliest m n p ρ i k := by
  have le := (le_max_right _ _).trans_eq (fixed p ρ hi hk)
  apply le_trans _ le
  exact le_trans (by simp [lt]) (Finset.le_sup
    (f:=fun l => if ρ i l < ρ i k then earliest m n p ρ i l + p i l else 0) (mem_range.mpr hj))

theorem route_next (p ρ : Grid) (hi : i+1 < m) (hj : j < n) :
    earliest m n p ρ i j + p i j ≤ earliest m n p ρ (i+1) j := by
  have le := (le_max_left _ _).trans_eq (fixed p ρ hi hj)
  simpa using le

theorem route (p ρ : Grid) (lt : i < k) (hk : k < m) (hj : j < n) :
    earliest m n p ρ i j + p i j ≤ earliest m n p ρ k j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|h
    · subst k;exact route_next p ρ hk hj
    · exact (ih h (by omega)).trans ((Nat.le_add_right _ _).trans (route_next p ρ hk hj))

#print axioms fixed
#print axioms machine
#print axioms route

end FinalT2.Order

