import Compose
namespace SharpFlow
open FlowShop.Compose
abbrev Grid := Nat → Nat → Nat
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cnt p n + if p n then 1 else 0

theorem strictCount {p q : Nat → Bool} {k n : Nat}
    (sub : ∀ j, p j = true → q j = true)
    (gap : p k = false) (hit : q k = true) (hk : k < n) :
    cnt p n < cnt q n := by
  have weak (m : Nat) : cnt p m ≤ cnt q m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      simp only [cnt]
      by_cases h : p i = true
      · simp [h, sub _ h, ih]
      · simp only [if_neg h]; split <;> omega
  induction n with
  | zero => omega
  | succ i ih =>
    simp only [cnt]
    by_cases eq : k = i
    · subst i
      have := weak k
      simp only [gap, hit, Bool.false_eq_true, ↓reduceIte]; omega
    · have := ih (by omega)
      by_cases h : p i = true
      · simp [h, sub _ h, this]
      · simp only [if_neg h]; split <;> omega

def precedes (q s : Grid) (i j k : Nat) : Prop :=
  s i j < s i k ∨
  (s i j = s i k ∧ (q i j < q i k ∨ (q i j = q i k ∧ j < k)))
instance (q s : Grid) (i j k : Nat) : Decidable (precedes q s i j k) := by
  unfold precedes
  infer_instance

def rank (q s : Grid) (n i j : Nat) :=
  cnt (fun l => decide (precedes q s i l j)) n
theorem rank_order {q s : Grid} {i j k n : Nat}
    (h : precedes q s i j k) (hj : j < n) : rank q s n i j < rank q s n i k := by
  apply strictCount (k:=j) _ _ _ hj
  · intro l
    simp only [decide_eq_true_eq, precedes]
    unfold precedes at h
    omega
  · simp [precedes]
  · exact decide_eq_true h
theorem rank_lt {q s : Grid} {n j : Nat} (i : Nat) (hj : j < n) :
    rank q s n i j < n := by
  have all (r : Nat) : cnt (fun _ => true) r = r := by
    induction r <;> simp_all [cnt]
  conv => rhs; rw [← all n]
  exact strictCount (k:=j) (fun _ _ => rfl) (by simp [precedes]) rfl hj

structure Excess (q s : Grid) (m n T : Nat) : Prop where
  cap : ∀ i j, i < m → j < n → s i j + q i j ≤ T
  job : ∀ i k j, i < k → k < m → j < n → s i j + q i j ≤ s k j
  mach : ∀ i j k, i < m → j < n → k < n → j ≠ k →
    s i j + q i j ≤ s i k ∨ s i k + q i k ≤ s i j
def liftTime (q s : Grid) (n i j : Nat) := s i j + i*n + rank q s n i j

theorem lift_schedule {q s : Grid} {m n T : Nat} (h : Excess q s m n T) :
    Schedule (fun i j => q i j + 1) (liftTime q s n) m n (T+m*n) := by
  have onMachine (i j k : Nat) (hi : i < m) (hj : j < n) (hk : k < n)
      (hjk : j ≠ k) (ord : precedes q s i j k) :
      liftTime q s n i j + (q i j + 1) ≤ liftTime q s n i k := by
    have r := rank_order ord hj
    have sep := h.mach i j k hi hj hk hjk
    unfold liftTime
    unfold precedes at ord
    omega
  constructor
  · intro i j hi hj
    have := h.cap i j hi hj
    have b := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at b
    have r := rank_lt (q:=q) (s:=s) i hj
    unfold liftTime
    omega
  · intro i k j hik hk hj
    have := h.job i k j hik hk hj
    have b := Nat.mul_le_mul_right n hik
    rw [Nat.succ_mul] at b
    have r := rank_lt (q:=q) (s:=s) i hj
    unfold liftTime
    omega
  · intro i j k hi hjk hk _ _
    by_cases ord : precedes q s i j k
    · exact Or.inl (onMachine i j k hi (by omega) hk (by omega) ord)
    · exact Or.inr (onMachine i k j hi hk (by omega) (by omega)
        (by unfold precedes at ord ⊢; omega))
end SharpFlow
