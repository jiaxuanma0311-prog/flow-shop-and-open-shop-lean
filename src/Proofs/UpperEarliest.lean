import Std

/-!
In a single batch each job contributes at most one interval.
Store the intervals in reverse machine order. The pair of an interval and
its tail identifies the occurrence, even for equal data. Numeric fields
and machine indices are nonnegative integers; both endpoints are included.
-/
namespace CurrentUpper

structure Interval where
  job : Nat
  lo : Nat
  hi : Nat
  p : Nat
  deriving Repr

def hits (x : Interval) (i : Nat) : Prop := x.lo ≤ i ∧ i ≤ x.hi
instance (x : Interval) (i : Nat) : Decidable (hits x i) := by unfold hits; infer_instance

def revKey (x y : Interval) : Bool :=
  decide (x.lo < y.lo ∨ (x.lo = y.lo ∧ y.job ≤ x.job))

def ordered (xs : List Interval) := xs.mergeSort revKey

theorem sorted (xs : List Interval) :
    (ordered xs).Pairwise (fun x y => revKey x y = true) := by
  apply List.sorted_mergeSort
  · intro a b c
    simp only [revKey, decide_eq_true_eq]
    omega
  · intro a b
    simp only [revKey, Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem perm (xs : List Interval) : (ordered xs).Perm xs := List.mergeSort_perm _ _

def work : List Interval → Nat → Nat
 | [], _ => 0
 | x::xs, i => (if hits x i then x.p else 0) + work xs i

theorem work_perm {ys xs : List Interval} (p : xs.Perm ys) (i : Nat) :
    work xs i = work ys i := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [work, ih]
  | swap => simp only [work]; omega
  | trans _ _ ih jh => exact ih.trans jh

def start (f : Nat → Nat) (x : Interval) : Nat → Nat
 | 0 => f 0
 | i+1 => if x.lo ≤ i then max (f (i+1)) (start f x i+x.p) else f (i+1)

def clock : List Interval → Nat → Nat
 | [], _ => 0
 | x::xs, i => if hits x i then start (clock xs) x i + x.p else clock xs i

theorem machine_ready (f : Nat → Nat) (x : Interval) (i : Nat) :
    f i ≤ start f x i := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => rw [start]; split <;> omega

theorem job_ready (f : Nat → Nat) (x : Interval) (i : Nat) (h : x.lo ≤ i) :
    start f x i + x.p ≤ start f x (i+1) := by
  rw [start, if_pos h]
  exact Nat.le_max_right _ _

theorem clock_mono (a b : List Interval) (i : Nat) :
    clock b i ≤ clock (a++b) i := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h := machine_ready (clock (ys++b)) y i
    rw [List.cons_append, clock]
    split <;> omega

theorem finishes_before_later (x y : Interval) (between older : List Interval)
    (i : Nat) (h : hits x i) :
    start (clock older) x i + x.p ≤ start (clock (between ++ x :: older)) y i := by
  have a := clock_mono between (x :: older) i
  rw [clock, if_pos h] at a
  exact Nat.le_trans a (machine_ready _ _ _)

def Limit (A L : Nat) (x : Interval) :=
  x.hi < x.lo + A ∧ (x.lo < x.hi → x.p ≤ L)

/-- Machine b is the first machine of a critical path ending on i. -/
def Charge (A L d : Nat) (xs : List Interval) :=
  ∀ i, clock xs i = 0 ∨ ∃ b, d ≤ b ∧ b ≤ i ∧ i < b + A ∧
    clock xs i ≤ work xs b + (i-b)*L

theorem step_machine {A L : Nat} {x : Interval} {xs : List Interval}
    (cap : Limit A L x) (prev : Charge A L x.lo xs)
    (i : Nat) (hi : hits x i) :
    ∃ b, x.lo ≤ b ∧ b ≤ i ∧ i < b + A ∧
      start (clock xs) x i + x.p ≤ work (x::xs) b + (i-b)*L := by
  unfold hits at hi
  unfold Limit at cap
  have direct (j : Nat) (hj : x.lo ≤ j ∧ j ≤ x.hi) :
      ∃ b, x.lo ≤ b ∧ b ≤ j ∧ j < b + A ∧
        clock xs j + x.p ≤ work (x::xs) b + (j-b)*L := by
    rcases prev j with zero|⟨b,lo,mid,top,bd⟩
    · refine ⟨j,hj.1,Nat.le_refl _,by omega,?_⟩
      rw [work,if_pos (show hits x j from hj),zero]
      omega
    · refine ⟨b,lo,mid,top,?_⟩
      rw [work,if_pos (show hits x b from ⟨lo,by omega⟩)]
      omega
  induction i with
  | zero => exact direct 0 hi
  | succ i ih =>
    rw [start]
    split
    next le =>
      by_cases h : start (clock xs) x i + x.p ≤ clock xs (i+1)
      · rw [Nat.max_eq_left h]; exact direct _ hi
      · rw [Nat.max_eq_right (by omega)]
        obtain ⟨b,lo,mid,_,bd⟩ := ih ⟨le,by omega⟩
        have p := cap.2 (by omega)
        refine ⟨b,lo,by omega,by omega,?_⟩
        rw [Nat.succ_sub mid,Nat.succ_mul]
        omega
    next => exact direct _ hi

theorem charge {A L d : Nat} {xs : List Interval}
    (s : xs.Pairwise (fun x y => revKey x y = true))
    (cap : ∀ x ∈ xs, Limit A L x) (low : ∀ x ∈ xs, d ≤ x.lo) :
    Charge A L d xs := by
  induction xs generalizing d with
  | nil => intro i; exact Or.inl rfl
  | cons x xs ih =>
    obtain ⟨root,srt⟩ := List.pairwise_cons.mp s
    have d0 := low x (by simp)
    have prev : Charge A L x.lo xs := by
      apply ih srt (fun y hy => cap y (by simp [hy]))
      intro y hy
      have t := root y hy
      simp only [revKey,decide_eq_true_eq] at t
      omega
    intro i
    rw [clock]
    split
    next h =>
      obtain ⟨b,lo,mid,top,bd⟩ :=
        step_machine (cap x (by simp)) prev i h
      exact Or.inr ⟨b,by omega,mid,top,bd⟩
    next =>
      rcases prev i with hz|⟨b,lo,mid,top,bd⟩
      · exact Or.inl hz
      · right
        refine ⟨b,by omega,mid,top,?_⟩
        rw [work]
        omega

theorem earliest_bound {A L W : Nat} (xs : List Interval)
    (cap : ∀ x ∈ xs, Limit A L x) (load : ∀ i, work xs i ≤ W) (i : Nat) :
    clock (ordered xs) i ≤ W + (A-1)*L := by
  have hcap : ∀ x ∈ ordered xs, Limit A L x :=
    fun x h => cap x ((perm xs).mem_iff.mp h)
  rcases charge (sorted xs) hcap (d:=0) (by intros;omega) i with hz|⟨b,lo,mid,top,bd⟩
  · omega
  · rw [work_perm (perm xs)] at bd
    have h := Nat.mul_le_mul_right L (show i-b ≤ A-1 by omega)
    exact Nat.le_trans bd (Nat.add_le_add (load b) h)

theorem batch_schedule {A L W : Nat} (xs : List Interval)
    (cap : ∀ x ∈ xs, Limit A L x) (load : ∀ i, work xs i ≤ W)
    (later older : List Interval) (x : Interval)
    (e : ordered xs = later ++ x::older) (i : Nat) (hi : hits x i) :
    let f := clock older
    start f x i + x.p ≤ W + (A-1)*L ∧
    (i < x.hi → start f x i + x.p ≤ start f x (i+1)) ∧
    (∀ y tail between, older = between ++ y::tail → hits y i →
      start (clock tail) y i + y.p ≤ start f x i) := by
  have h := earliest_bound xs cap load i
  rw [e] at h
  have c := clock_mono later (x::older) i
  rw [clock, if_pos hi] at c
  refine ⟨Nat.le_trans c h, fun _ => job_ready _ x _ hi.1, ?_⟩
  intro y tail between eq hy
  rw [eq]
  exact finishes_before_later y x between tail i hy

end CurrentUpper
