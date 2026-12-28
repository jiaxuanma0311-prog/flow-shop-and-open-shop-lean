import Std

/-!
Section 3.5. Matrices are indexed by natural numbers, with the active
indices 0,...,m-1. Start times are integral. Empty visits impose job
precedences but do not exclude any other operation from their machine.
-/
namespace FlowShop.Balance

abbrev Matrix := Nat → Nat → Nat

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

theorem sum_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem sum_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Nat.add_zero]

theorem sum_swap (p : Matrix) (m n : Nat) :
    total (fun i => total (p i) n) m =
    total (fun j => total (fun i => p i j) m) n := by
  induction m with
  | zero => simp only [total, sum_zero]
  | succ m ih =>
    change total (fun i => total (p i) n) m + total (p m) n =
      total (fun j => total (fun i => p i j) m + p m j) n
    rw [sum_add (fun j => total (fun i => p i j) m) (p m), ih]

theorem sum_bounds (f : Nat → Nat) (n a b : Nat)
    (h : ∀ i, i < n → a ≤ f i ∧ f i ≤ b) :
    n * a ≤ total f n ∧ total f n ≤ n * b := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    rw [Nat.succ_mul, Nat.succ_mul, total]
    omega

theorem prefix_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    total f m ≤ total f n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m
            exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n + 1
    · exact e ▸ Nat.le_refl _
    · have := ih (by omega)
      change total f m ≤ total f n + f n
      omega

theorem prefix_end (f : Nat → Nat) {i n : Nat} (h : i < n) :
    total f i + f i ≤ total f n :=
  prefix_mono f (m := i+1) h

def row (p : Matrix) (m i : Nat) := total (p i) m
def col (p : Matrix) (m j : Nat) := total (fun i => p i j) m

def border (x : Nat) (a b : Nat → Nat) (p : Matrix) : Matrix
  | 0, 0 => x
  | 0, j + 1 => b j
  | i + 1, 0 => a i
  | i + 1, j + 1 => p i j

theorem pop_first (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total f (n+1) + f (n+1) =
      f 0 + (total (fun i => f (i+1)) n + f (n+1))
    rw [ih, Nat.add_assoc]

def Balanced (p : Matrix) (m L : Nat) : Prop :=
  ∀ i, i < m → row p m i = L ∧ col p m i = L

theorem border_balanced {p : Matrix} {m L D : Nat} {a b : Nat → Nat}
    (ha : ∀ i, i < m → a i + row p m i = L)
    (hb : ∀ j, j < m → b j + col p m j = L)
    (h1 : total a m = D) (h2 : total b m = D) (hD : D ≤ L) :
    Balanced (border (L-D) a b p) (m+1) L := by
  intro i hi
  unfold row col
  rw [pop_first, pop_first (fun i' => border (L-D) a b p i' i) m]
  cases i with
  | zero =>
    change L - D + total b m = L ∧ L - D + total a m = L
    omega
  | succ i =>
    exact ⟨ha i (by omega), hb i (by omega)⟩

def Fits (p s : Matrix) (m C : Nat) : Prop :=
  (∀ i j, i < m → j < m → s i j + p i j ≤ C) ∧
  (∀ i k j, i < k → k < m → j < m → s i j + p i j ≤ s k j) ∧
  (∀ i j k, i < m → j < k → k < m → 0 < p i j → 0 < p i k →
    s i j + p i j ≤ s i k ∨ s i k + p i k ≤ s i j)

def Sched (p : Matrix) (m C : Nat) : Prop := ∃ s, Fits p s m C

theorem restrict {p s : Matrix} {m C x : Nat} {a b : Nat → Nat}
    (h : Fits (border x a b p) s (m+1) C) :
    Fits p (fun i j => s (i+1) (j+1)) m C := by
  obtain ⟨cap, route, mach⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    exact cap (i+1) (j+1) (by omega) (by omega)
  · intro i k j hik hk hj
    exact route (i+1) (k+1) (j+1) (by omega) (by omega) (by omega)
  · intro i j k hi hj hk h1 h2
    exact mach (i+1) (j+1) (k+1) (by omega) (by omega) (by omega) h1 h2

def extend (s : Matrix) (a b : Nat → Nat) (C D : Nat) :=
  border D (fun i => D + C + total a i) (fun j => total b j)
    (fun i j => D + s i j)

theorem extend_fits {p s : Matrix} {m C x D : Nat} {a b : Nat → Nat}
    (h : Fits p s m C) (ha : total a m = D) (hb : total b m = D)
    (hx : x ≤ C) :
    Fits (border x a b p) (extend s a b C D) (m+1) (C+2*D) := by
  obtain ⟨cap, route, mach⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    cases i <;> cases j <;> simp only [extend, border]
    · omega
    · rename_i j
      have := prefix_end b (i:=j) (n:=m) (by omega)
      omega
    · rename_i i
      have := prefix_end a (i:=i) (n:=m) (by omega)
      omega
    · rename_i i j
      have := cap i j (by omega) (by omega)
      omega
  · intro i k j hik hk hj
    cases k with
    | zero => omega
    | succ k =>
      cases i <;> cases j <;> simp only [extend, border]
      · omega
      · rename_i j
        have := prefix_end b (i:=j) (n:=m) (by omega)
        omega
      · rename_i i
        have := prefix_end a (i:=i) (n:=k) (by omega)
        omega
      · rename_i i j
        have := route i k j (by omega) (by omega) (by omega)
        omega
  · intro i j k hi hjk hk h1 h2
    cases k with
    | zero => omega
    | succ k =>
      cases i <;> cases j <;> simp only [extend, border] at *
      · right
        have := prefix_end b (i:=k) (n:=m) (by omega)
        omega
      · rename_i j
        left
        exact prefix_end b (i:=j) (n:=k) (by omega)
      · rename_i i
        right
        have := cap i k (by omega) (by omega)
        omega
      · rename_i i j
        have := mach i j k (by omega) (by omega) (by omega) h1 h2
        omega

def deficit (f : Nat → Nat) (L : Nat) := fun i => L - f i

theorem total_deficit {f : Nat → Nat} {L m : Nat} (h : ∀ i, i < m → f i ≤ L) :
    total (deficit f L) m + total f m = m * L := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have pre := ih (fun i hi => h i (by omega))
    have last := h m (by omega)
    rw [total, total, Nat.succ_mul]
    unfold deficit at *
    omega

theorem size_bounds {m R : Nat} (hR : 3 ≤ R) (hr : R ≤ m) :
    let Q := (m^2+1)*R
    3*m^2 < Q ∧ (m+1)^2 < Q+m ∧ Q+m < (m+1)^3 := by
  dsimp only
  have lo := Nat.mul_le_mul_left (m^2+1) hR
  have hi := Nat.mul_le_mul_left (m^2+1) hr
  have sq : m ≤ m*m := by
    have := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    simpa using this
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
    Nat.add_mul, Nat.mul_add] at *
  omega

def Near (p : Matrix) (m Q : Nat) : Prop :=
  ∀ i, i < m →
    (Q ≤ row p m i ∧ row p m i < Q + m) ∧
    (Q ≤ col p m i ∧ col p m i < Q + m)

def pad (p : Matrix) (m Q : Nat) : Matrix :=
  let a := deficit (row p m) (Q+m)
  let b := deficit (col p m) (Q+m)
  border (Q+m - total a m) a b p

theorem padding {p : Matrix} {m Q : Nat} (bounds : Near p m Q)
    (big : 3*m^2 < Q) :
    Balanced (pad p m Q) (m+1) (Q+m) ∧
    (∀ C, Q ≤ C → Sched p m C → Sched (pad p m Q) (m+1) (C+2*m^2)) ∧
    (∀ T, Sched (pad p m Q) (m+1) T → Sched p m T) := by
  let a := deficit (row p m) (Q+m)
  let b := deficit (col p m) (Q+m)
  let D := total a m
  have eq : total b m = D := by
    have er := total_deficit (f := row p m) (m:=m) (L:=Q+m)
      (fun i hi => Nat.le_of_lt (bounds i hi).1.2)
    have ec := total_deficit (f := col p m) (m:=m) (L:=Q+m)
      (fun i hi => Nat.le_of_lt (bounds i hi).2.2)
    have same : total (row p m) m = total (col p m) m := sum_swap p m m
    unfold D a b
    omega
  have dd : m ≤ D ∧ D ≤ m^2 := by
    have h := sum_bounds a m 1 m (by
      intro i hi
      have := (bounds i hi).1
      simp only [a, deficit]
      omega)
    simpa [D, Nat.pow_two] using h
  have corner : Q+m-D ≤ Q := by omega
  change Balanced (border (Q+m-D) a b p) (m+1) (Q+m) ∧ _
  refine ⟨border_balanced ?_ ?_ rfl eq (by omega), ?_, ?_⟩
  · intro i hi
    exact Nat.sub_add_cancel (Nat.le_of_lt (bounds i hi).1.2)
  · intro i hi
    exact Nat.sub_add_cancel (Nat.le_of_lt (bounds i hi).2.2)
  · rintro C hC ⟨s, hs⟩
    have ext := extend_fits hs (a:=a) (b:=b) (D:=D) (x:=Q+m-D) rfl eq (by omega)
    refine ⟨extend s a b C D, ?_, ext.2⟩
    intro i j hi hj
    have h := ext.1 i j hi hj
    change extend s a b C D i j + border (Q+m-D) a b p i j ≤ C + 2*m^2
    omega
  · rintro T ⟨s, hs⟩
    exact ⟨_, restrict (x:=Q+m-D) (a:=a) (b:=b) (p:=p) hs⟩

/-- A is the number K^t of colors. The input here is the initial square
instance of Section 3.4. Both implications use the very same padded matrix. -/
theorem balance_gap {p : Matrix} {m R : Nat} (hR : 3 ≤ R) (hr : R ≤ m)
    (near : Near p m ((m^2+1)*R)) :
    let Q := (m^2+1)*R
    let L := Q+m
    let p' := pad p m Q
    (m+1)^2 < L ∧ L < (m+1)^3 ∧ Balanced p' (m+1) L ∧
    (∀ A, 1 ≤ A → Sched p m (2*A*Q + m^2) →
      ∃ C, C < (2*A+1)*Q ∧ Sched p' (m+1) C) ∧
    (∀ T, ¬ Sched p m T → ¬ Sched p' (m+1) T) := by
  intro Q L p'
  obtain ⟨big, lo, hi⟩ := size_bounds hR hr
  obtain ⟨bal, yes, no⟩ := padding near big
  refine ⟨lo, hi, bal, ?_, fun T hn h' => hn (no T h')⟩
  intro A ha h
  have hq : Q ≤ 2*A*Q := by
    have hle := Nat.mul_le_mul_right Q (show 1 ≤ 2*A by omega)
    simpa using hle
  refine ⟨_, ?_, yes (2*A*Q + m^2) (by omega) h⟩
  rw [Nat.add_mul, Nat.one_mul]
  change 3*m^2 < Q at big
  omega

end FlowShop.Balance
