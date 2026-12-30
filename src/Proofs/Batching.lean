import Std

/-!
F, Section 2. Zero-based machines, inclusive intervals, integral processing
times. Jobs are list occurrences, so equal intervals are not identified.
The list is in reverse order of insertion; its tail is colored first.
-/
namespace FlowShop.Batching

structure Segment where
  lo : Nat
  hi : Nat
  p : Nat

def Covers (x : Segment) (i : Nat) : Prop := x.lo ≤ i ∧ i ≤ x.hi

def weight (x : Segment) (i : Nat) : Nat :=
  if x.lo ≤ i ∧ i ≤ x.hi then x.p else 0

def work : List Segment → Nat → Nat
  | [], _ => 0
  | x :: xs, i => weight x i + work xs i

def Sorted : List Segment → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y.lo ≤ x.lo) ∧ Sorted xs

abbrev Painted := Segment × Nat

def used : List Painted → Nat → Nat → Nat
  | [], _, _ => 0
  | x :: xs, i, c => (if x.2 = c then weight x.1 i else 0) + used xs i c

def below : List Painted → Nat → Nat → Nat
  | [], _, _ => 0
  | x :: xs, i, k => (if x.2 < k then weight x.1 i else 0) + below xs i k

theorem below_le (xs : List Painted) (i k : Nat) :
    below xs i k ≤ work (xs.map Prod.fst) i := by
  induction xs with
  | nil => simp [below, work]
  | cons x xs ih =>
    simp only [below, List.map_cons, work]
    split <;> omega

theorem below_step (xs : List Painted) (i k : Nat) :
    below xs i (k+1) = below xs i k + used xs i k := by
  induction xs with
  | nil => simp [below, used]
  | cons x xs ih =>
    simp only [below, used, ih]
    split <;> split <;> split <;> omega

/-- Choose the least loaded of colors 0,...,k, breaking ties by index. -/
def choose (xs : List Painted) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let c := choose xs i k
    if used xs i (k+1) < used xs i c then k+1 else c

theorem choose_le (xs : List Painted) (i k : Nat) : choose xs i k ≤ k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    simp only [choose]
    split <;> omega

theorem minimal (xs : List Painted) (i k c : Nat) (hc : c ≤ k) :
    used xs i (choose xs i k) ≤ used xs i c := by
  induction k with
  | zero =>
    have e : c = 0 := by omega
    simp [e, choose]
  | succ k ih =>
    by_cases h : c ≤ k
    · have cmp := ih h
      simp only [choose]
      split <;> omega
    · have e : c = k+1 := by omega
      subst c
      simp only [choose]
      split <;> omega

theorem chosen_load (xs : List Painted) (i A : Nat) :
    A * used xs i (choose xs i (A-1)) ≤ work (xs.map Prod.fst) i := by
  have h : ∀ k ≤ A, k * used xs i (choose xs i (A-1)) ≤ below xs i k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have before := ih (by omega)
      have next := minimal xs i (A-1) k (by omega)
      rw [Nat.succ_mul, below_step]
      exact Nat.add_le_add before next
  exact Nat.le_trans (h A (Nat.le_refl A)) (below_le xs i A)

def paint (A : Nat) : List Segment → List Painted
  | [] => []
  | x :: xs =>
    let ys := paint A xs
    (x, choose ys x.lo (A-1)) :: ys

theorem forget (A : Nat) (xs : List Segment) :
    (paint A xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [paint, List.map_cons, ih]

theorem color_bound {A : Nat} (ha : 0 < A) (xs : List Segment) :
    ∀ x ∈ paint A xs, x.2 < A := by
  induction xs with
  | nil => simp [paint]
  | cons x xs ih =>
    intro y hy
    simp only [paint, List.mem_cons] at hy
    rcases hy with h | h
    · subst y
      have cmp := choose_le (paint A xs) x.lo (A-1)
      exact Nat.lt_of_le_of_lt cmp (by omega)
    · exact ih y h

/-- Every previously colored interval covering i also covers s. -/
theorem pull_back (xs : List Painted) (s i c : Nat)
    (prev : ∀ y ∈ xs, y.1.lo ≤ s) (si : s ≤ i) :
    used xs i c ≤ used xs s c := by
  induction xs with
  | nil => simp [used]
  | cons x xs ih =>
    have start := prev x (by simp)
    have tail := ih (fun y hy => prev y (List.mem_cons_of_mem x hy))
    simp only [used]
    apply Nat.add_le_add _ tail
    by_cases color : x.2 = c
    · simp only [if_pos color, weight]
      split <;> split <;> omega
    · simp only [if_neg color, Nat.le_refl]

def Fits (A L : Nat) (x : Segment) : Prop :=
  x.lo ≤ x.hi ∧ x.hi < A ∧ x.p ≤ L

/-- Every machine-color pair has load at most floor(W/A)+L. -/
theorem greedy_bound {A W L : Nat} (ha : 0 < A) (xs : List Segment)
    (hs : Sorted xs) (fit : ∀ x ∈ xs, Fits A L x) (hw : ∀ i, work xs i ≤ W) :
    ∀ i c, used (paint A xs) i c ≤ W / A + L := by
  induction xs with
  | nil => simp [paint, used]
  | cons x xs ih =>
    have htail : ∀ i, work xs i ≤ W := by
      intro i
      have h := hw i
      simp only [work] at h
      omega
    have p := (fit x (by simp)).2.2
    have old := ih hs.2 (fun y hy => fit y (List.mem_cons_of_mem x hy)) htail
    intro i c
    by_cases he : choose (paint A xs) x.lo (A-1) = c
    · have low : used (paint A xs) x.lo c ≤ W / A := by
        have h := chosen_load (paint A xs) x.lo A
        rw [he, forget] at h
        apply (Nat.le_div_iff_mul_le ha).mpr
        rw [Nat.mul_comm]
        exact Nat.le_trans h (htail x.lo)
      simp only [paint, used, if_pos he, weight]
      by_cases hi : x.lo ≤ i ∧ i ≤ x.hi
      · rw [if_pos hi]
        have prev : ∀ y ∈ paint A xs, y.1.lo ≤ x.lo := by
          intro y hy
          apply hs.1 y.1
          rw [← forget A xs]
          exact List.mem_map.mpr ⟨y, hy, rfl⟩
        have cmp := pull_back (paint A xs) x.lo i c prev hi.1
        omega
      · rw [if_neg hi, Nat.zero_add]
        exact old i c
    · simp only [paint, used, if_neg he, Nat.zero_add]
      exact old i c

/-- Occurrences are addressed by the item and its suffix. -/
inductive At : List Painted → Painted → List Painted → Prop where
  | first (x : Painted) (xs : List Painted) : At (x :: xs) x xs
  | next (y : Painted) {xs x tail} : At xs x tail → At (y :: xs) x tail

theorem at_mem {xs x tail} (h : At xs x tail) : x ∈ xs := by
  induction h with
  | first => simp
  | next y _ ih => exact List.mem_cons_of_mem y ih

theorem order {xs x y t u} (hx : At xs x t) (hy : At xs y u) :
    (x = y ∧ t = u) ∨ At t y u ∨ At u x t := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    cases hx with
    | first =>
      cases hy with
      | first => exact Or.inl ⟨rfl, rfl⟩
      | next _ h => exact Or.inr (Or.inl h)
    | next _ h =>
      cases hy with
      | first => exact Or.inr (Or.inr h)
      | next _ h' => exact ih h h'

/-- Start in round i+c, after all earlier jobs of color c covering i. -/
def start (d i : Nat) (x : Painted) (t : List Painted) : Nat :=
  (i + x.2) * d + used t i x.2

theorem finish_in_load {xs x t i} (h : At xs x t) (hi : Covers x.1 i) :
    used t i x.2 + x.1.p ≤ used xs i x.2 := by
  induction h with
  | first =>
    unfold Covers at hi
    simp [used, weight, hi, Nat.add_comm]
  | next y _ ih =>
    specialize ih hi
    simp only [used]
    omega

theorem within_round {xs x t i d} (cap : ∀ i c, used xs i c ≤ d)
    (hx : At xs x t) (hi : Covers x.1 i) :
    start d i x t + x.1.p ≤ (i + x.2 + 1) * d := by
  unfold start
  rw [Nat.succ_mul, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans (finish_in_load hx hi) (cap i x.2)) _

theorem later_round {xs x t i d} (cap : ∀ i c, used xs i c ≤ d)
    (hx : At xs x t) (hi : Covers x.1 i)
    (y : Painted) (u : List Painted) (j : Nat) (hlt : i + x.2 < j + y.2) :
    start d i x t + x.1.p ≤ start d j y u := by
  apply Nat.le_trans (within_round cap hx hi)
  exact Nat.le_trans (Nat.mul_le_mul_right d hlt) (Nat.le_add_right _ _)

theorem machine_exclusion {xs x t y u i d} (cap : ∀ i c, used xs i c ≤ d)
    (hx : At xs x t) (hy : At xs y u) (hi : Covers x.1 i) (hj : Covers y.1 i)
    (hne : ¬(x = y ∧ t = u)) :
    start d i x t + x.1.p ≤ start d i y u ∨
    start d i y u + y.1.p ≤ start d i x t := by
  by_cases hc : x.2 = y.2
  · rcases order hx hy with eq | h | h
    · exact False.elim (hne eq)
    · right
      have h' := finish_in_load h hj
      unfold start
      rw [hc, Nat.add_assoc]
      exact Nat.add_le_add_left h' _
    · left
      have h' := finish_in_load h hi
      unfold start
      rw [← hc, Nat.add_assoc]
      exact Nat.add_le_add_left h' _
  · by_cases lt : x.2 < y.2
    · exact Or.inl (later_round cap hx hi y u i (by omega))
    · exact Or.inr (later_round cap hy hj x t i (by omega))

structure RoundSchedule (xs : List Segment) (ys : List Painted) (A d : Nat) : Prop where
  allJobs : ys.map Prod.fst = xs
  allColors : ∀ x ∈ ys, x.2 < A
  load : ∀ i c, used ys i c ≤ d
  slots : ∀ x t i, At ys x t → Covers x.1 i →
    (i + x.2) * d ≤ start d i x t ∧
    start d i x t + x.1.p ≤ (i + x.2 + 1) * d ∧
    i + x.2 < 2*A - 1 ∧ start d i x t + x.1.p ≤ (2*A - 1) * d
  jobOrder : ∀ x t i j, At ys x t → Covers x.1 i → i < j → Covers x.1 j →
    start d i x t + x.1.p ≤ start d j x t
  capacity : ∀ x t y u i, At ys x t → At ys y u → Covers x.1 i → Covers y.1 i →
    ¬(x = y ∧ t = u) →
    start d i x t + x.1.p ≤ start d i y u ∨
    start d i y u + y.1.p ≤ start d i x t

/-- Lemma 2, including actual integral start times and feasibility. -/
theorem lemma2 {A W L : Nat} (ha : 0 < A) (xs : List Segment)
    (hs : Sorted xs) (fit : ∀ x ∈ xs, Fits A L x) (hw : ∀ i, work xs i ≤ W) :
    RoundSchedule xs (paint A xs) A (W / A + L) := by
  have cap := greedy_bound ha xs hs fit hw
  refine ⟨forget A xs, color_bound ha xs, cap, ?_, ?_, ?_⟩
  · intro x t i hx hi
    have m := at_mem hx
    have hc := color_bound ha xs x m
    have hm : x.1 ∈ xs := by
      rw [← forget A xs]
      exact List.mem_map.mpr ⟨x, m, rfl⟩
    have hiA := Nat.lt_of_le_of_lt hi.2 (fit x.1 hm).2.1
    have hr : i + x.2 < 2*A - 1 := by omega
    have hf := within_round cap hx hi
    exact ⟨Nat.le_add_right _ _, hf, hr, Nat.le_trans hf (Nat.mul_le_mul_right _ hr)⟩
  · intro x t i j hx hi lt _
    exact later_round cap hx hi x t j (by omega)
  · intro x t y u i hx hy hi hj hne
    exact machine_exclusion cap hx hy hi hj hne

#print axioms lemma2

/-! Last step of Lemma 1. -/
def up (x d : Nat) := (x+d-1) / d
def stamp (s p : Nat) := up s p * p

theorem ceil_spec (x d : Nat) (hd : 0 < d) :
    x ≤ up x d * d ∧ up x d * d < x + d := by
  have hm := Nat.mod_add_div (x+d-1) d
  have hr := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm d] at hm
  unfold up
  omega

theorem stamp_window (s p : Nat) (hp : 0 < p) :
    s ≤ stamp s p ∧ stamp s p < s+p ∧
    stamp s p + 1 ≤ s + p ∧ s < stamp s p + 1 := by
  have spec := ceil_spec s p hp
  unfold stamp
  omega

theorem strict_stamps {s p t q : Nat} (hp : 0 < p) (hq : 0 < q)
    (disjoint : s+p ≤ t) : stamp s p < stamp t q :=
  Nat.lt_of_lt_of_le (stamp_window s p hp).2.1
    (Nat.le_trans disjoint (stamp_window t q hq).1)

/-- At each positive p dividing D we map the time stamp to a distinct
    index in a set of exactly 6D/p possible integer indices. -/
theorem stamp_budget {p D : Nat} (hp : 0 < p) (hd : p ∣ D) :
    ∃ n, n*p = 6*D ∧ ∀ s, s+p ≤ 6*D → up s p < n := by
  obtain ⟨k, hk⟩ := hd
  have width : (6*k)*p = 6*D := by rw [hk]; ac_rfl
  refine ⟨6*k, width, ?_⟩
  intro s hs
  by_cases h : up s p < 6*k
  · exact h
  · have h' := Nat.mul_le_mul_right p (show 6*k ≤ up s p by omega)
    have high := (ceil_spec s p hp).2
    omega

/-! Concrete accounting bounds for Theorem 1.
    m*a = A*B, so all inequalities can be kept integral. -/
def groupTime (A W L : Nat) := (2*A-1) * (W / A + L)

theorem expansion_time {A W L m B C : Nat}
    (hw : W*m ≤ C*(A*B)) (hl : L*m ≤ B) :
    groupTime A W L * m ≤ (2*(C+1)) * (A*B) := by
  have divBound := Nat.mul_le_mul_right m (Nat.div_mul_le_self W A)
  have mulBound := Nat.mul_le_mul_left A hl
  calc
    groupTime A W L * m ≤ (2*A)*(W/A+L)*m :=
      Nat.mul_le_mul_right m (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ = 2 * ((W/A*A)*m + A*(L*m)) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_add 2]
      ac_rfl
    _ ≤ 2 * (C*(A*B) + A*B) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_trans divBound hw) mulBound)
    _ = (2*(C+1)) * (A*B) := by rw [Nat.mul_assoc 2, Nat.succ_mul C]

theorem size_product {m K D : Nat} (hk : 0 < K) (hkm : K ≤ m)
    (hd : D < 10*K) : D * up m K ≤ 20*m := by
  have h := ceil_spec m K hk
  calc
    D * up m K ≤ (10*K) * up m K := Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
    _ = 10 * (up m K * K) := by ac_rfl
    _ ≤ 20*m := by omega

theorem per_type {m D A B C : Nat} (h : D*A ≤ 20*m) :
    6*D * (C*(A*B)) ≤ (120*C*B)*m := by
  calc
    6*D * (C*(A*B)) = (6*C*B)*(D*A) := by ac_rfl
    _ ≤ (6*C*B)*(20*m) := Nat.mul_le_mul_left _ h
    _ = (120*C*B)*m := by
      change _ = ((6*20)*C*B)*m
      ac_rfl

theorem sum_bound (xs : List Nat) (m cap : Nat) (hs : ∀ x ∈ xs, x*m ≤ cap) :
    xs.sum * m ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have here := hs x (by simp)
    have rest := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
    omega

structure Tier where
  p : Nat
  times : List Nat

def TierBound (m D A B C : Nat) (t : Tier) : Prop :=
  t.times.length * t.p ≤ 6*D ∧
  ∀ x ∈ t.times, x*m ≤ t.p*(C*(A*B))

theorem long_time {m D A B C : Nat} (h : D*A ≤ 20*m)
    (t : Tier) (ht : TierBound m D A B C t) :
    t.times.sum * m ≤ (120*C*B)*m := by
  calc
    _ ≤ t.times.length * (t.p*(C*(A*B))) := sum_bound t.times m _ ht.2
    _ = (t.times.length * t.p) * (C*(A*B)) := by rw [Nat.mul_assoc]
    _ ≤ 6*D * (C*(A*B)) := Nat.mul_le_mul_right _ ht.1
    _ ≤ _ := per_type h

def GroupBound (A W L : Nat) (xs : List Segment) : Prop :=
  Sorted xs ∧ (∀ x ∈ xs, Fits A L x) ∧ (∀ i, work xs i ≤ W)

/-- Conditional transfer from a batching certificate to the segment
    schedules and the combined makespan bound.  Here C is an integral
    upper bound on the constant coefficient load in Lemma 1. -/
theorem transfer {m K D B C A W L h e : Nat}
    (hk : 0 < K) (hkm : K ≤ m) (ha : A = up m K) (hd : D < 10*K)
    (hh : 0 < h) (hw : W*m ≤ C*(A*B)) (hl : L*m ≤ B)
    (ts : List Tier) (groups : List (List (List Segment)))
    (td : ts.length ≤ h) (te : ts.length ≤ 1+e)
    (ht : ∀ t ∈ ts, TierBound m D A B C t)
    (hn : groups.length ≤ 6*D)
    (hg : ∀ b ∈ groups, ∀ g ∈ b, GroupBound A W L g) :
    (∀ b ∈ groups, ∀ g ∈ b, RoundSchedule g (paint A g) A (W/A+L)) ∧
    (ts.map (fun t => t.times.sum)).sum + groups.length * groupTime A W L ≤
      min h (1+e) * (120*C*B + 120*(2*(C+1))*B) := by
  have hm : 0 < m := by omega
  have hp : D * A ≤ 20*m := by rw [ha]; exact size_product hk hkm hd
  constructor
  · have positive : 0 < A := by
      have lower := (ceil_spec m K hk).1
      rw [← ha] at lower
      by_cases hz : A = 0
      · simp [hz] at lower
        omega
      · omega
    intro b hb g hbg
    have gfit := hg b hb g hbg
    exact lemma2 positive g gfit.1 gfit.2.1 gfit.2.2
  · rw [Nat.mul_add]
    apply Nat.add_le_add
    · apply Nat.le_of_mul_le_mul_right _ hm
      have ht' : ∀ x ∈ ts.map (fun t => t.times.sum), x*m ≤ 120*C*B*m := by
        intro x hx
        obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hx
        exact long_time hp t (ht t hmem)
      have hs := sum_bound _ _ _ ht'
      rw [List.length_map] at hs
      rw [Nat.mul_assoc (min h (1+e))]
      exact Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨td, te⟩))
    · have hmin : 1 ≤ min h (1+e) := Nat.le_min.mpr ⟨hh, by omega⟩
      apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ hmin)
      apply Nat.le_of_mul_le_mul_right _ hm
      rw [Nat.mul_assoc groups.length]
      exact Nat.le_trans (Nat.mul_le_mul hn (expansion_time hw hl)) (per_type hp)

#print axioms strict_stamps
#print axioms stamp_budget
#print axioms transfer

/-! Removing the sorted-input precondition and deriving the two
    nominal-type counts directly from dyadic rounding. -/
def reversedLE (x y : Segment) : Bool := decide (y.lo ≤ x.lo)

theorem sorted_sort (xs : List Segment) : Sorted (xs.mergeSort reversedLE) := by
  have tri : ∀ (a b c : Segment), reversedLE a b = true → reversedLE b c = true →
      reversedLE a c = true := by
    intro a b c
    simp [reversedLE]
    omega
  have total : ∀ a b, (reversedLE a b || reversedLE b a) = true := by
    intro a b
    simp [reversedLE]
    omega
  have conv : ∀ ls : List Segment,
      List.Pairwise (fun a b => reversedLE a b = true) ls → Sorted ls := by
    intro ls
    induction ls with
    | nil => intro _; exact True.intro
    | cons x xs ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      exact ⟨fun y hy => of_decide_eq_true (h1 y hy), ih h2⟩
  exact conv _ (List.sorted_mergeSort tri total xs)

theorem perm_work {xs ys : List Segment} (hp : xs.Perm ys) (i : Nat) :
    work xs i = work ys i := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [work, ih]
  | swap x y xs => simp only [work]; omega
  | trans _ _ ih ih' => exact Eq.trans ih ih'

theorem lemma2_unsorted {A W L : Nat} (ha : 0 < A) (xs : List Segment)
    (fit : ∀ x ∈ xs, Fits A L x) (hw : ∀ i, work xs i ≤ W) :
    let ys := xs.mergeSort reversedLE
    ys.Perm xs ∧ RoundSchedule ys (paint A ys) A (W/A+L) := by
  have hp := List.mergeSort_perm xs reversedLE
  refine ⟨hp, lemma2 ha _ (sorted_sort xs) ?_ ?_⟩
  · exact fun x h => fit x (hp.mem_iff.mp h)
  · intro i
    rw [perm_work hp]
    exact hw i

theorem count_sub {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp nd
    have hm := sub x (by simp)
    have hlen : 0 < ys.length := by
      cases ys with
      | nil => simp at hm
      | cons => simp
    have small : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a h
      have ne : a ≠ x := by intro eq; subst a; exact hx h
      exact (List.mem_erase_of_ne ne).mpr (sub a (by simp [h]))
    have cmp := ih hn small
    rw [List.length_erase_of_mem hm] at cmp
    simp only [List.length_cons]
    omega

/-- If every type is obtained from an original processing time and its
    exponent is minimal, both bounds follow. No injectivity of rounding
    is needed. Here e may be any exponent with K ≤ 2^e. -/
theorem type_count {ts : List Tier} {times : List Nat} {K e m A B : Nat}
    (roundExp : Nat → Nat)
    (nd : (ts.map Tier.p).Nodup)
    (origin : ∀ t ∈ ts, ∃ x ∈ times, t.p = 2 ^ roundExp x)
    (leB : ∀ x ∈ times, x ≤ B)
    (minimalExp : ∀ x ∈ times, ∀ j, x*m ≤ 2^j * (A*B) → roundExp x ≤ j)
    (groups : m ≤ K*A) (pow : K ≤ 2^e) :
    ts.length ≤ times.length ∧ ts.length ≤ 1+e := by
  have origin' : ∀ p ∈ ts.map Tier.p, ∃ x ∈ times, p = 2 ^ roundExp x := by
    intro p hp
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hp
    exact origin t hmem
  constructor
  · have sub : ∀ p ∈ ts.map Tier.p, p ∈ times.map (fun x => 2 ^ roundExp x) := by
      intro p hp
      obtain ⟨x, hx, eq⟩ := origin' p hp
      exact List.mem_map.mpr ⟨x, hx, eq.symm⟩
    simpa only [List.length_map] using count_sub nd sub
  · have sub : ∀ p ∈ ts.map Tier.p, p ∈ (List.range (1+e)).map (fun j => 2 ^ j) := by
      intro p hp
      obtain ⟨x, hx, eq⟩ := origin' p hp
      have hval : x*m ≤ 2^e * (A*B) := by
        calc
          x*m ≤ B * (2^e * A) :=
            Nat.mul_le_mul (leB x hx) (Nat.le_trans groups (Nat.mul_le_mul_right A pow))
          _ = _ := by ac_rfl
      have he := minimalExp x hx e hval
      exact List.mem_map.mpr ⟨roundExp x, List.mem_range.mpr (by omega), eq.symm⟩
    simpa only [List.length_map, List.length_range] using count_sub nd sub

#print axioms lemma2_unsorted
#print axioms type_count

theorem all_occurrences (before : List Painted) (x : Painted) (t : List Painted) :
    At (before ++ x :: t) x t := by
  induction before with
  | nil => exact At.first x t
  | cons y ys ih => exact At.next y ih

/-- An index represents one distinct time stamp divided by p. -/
def BatchKeys (p D n : Nat) : Prop :=
  ∃ keys : List Nat, keys.length = n ∧ keys.Nodup ∧
    ∀ j ∈ keys, ∃ s, s+p ≤ 6*D ∧ j = up s p

theorem key_count {p D n : Nat} (hp : 0 < p) (hd : p ∣ D) (h : BatchKeys p D n) :
    n*p ≤ 6*D := by
  obtain ⟨keys, rfl, distinct, fromStarts⟩ := h
  obtain ⟨k, eq, small⟩ := stamp_budget hp hd
  have sub : ∀ j ∈ keys, j ∈ List.range k := by
    intro j hj
    obtain ⟨s, hs, rfl⟩ := fromStarts j hj
    exact List.mem_range.mpr (small s hs)
  have le := count_sub distinct sub
  rw [List.length_range] at le
  exact Nat.le_trans (Nat.mul_le_mul_right p le) (Nat.le_of_eq eq)

/-- Combining the nominal type count, distinct stamp bound, and
    interval schedules with the total duration estimate. -/
theorem verified_transfer {m K D B C A W L e : Nat}
    (hk : 0 < K) (hkm : K ≤ m) (ha : A = up m K) (hd : D < 10*K)
    (hw : W*m ≤ C*(A*B)) (hl : L*m ≤ B)
    (times : List Nat) (ts : List Tier) (groups : List (List (List Segment)))
    (hh : 0 < times.length) (roundExp : Nat → Nat)
    (nd : (ts.map Tier.p).Nodup)
    (origin : ∀ t ∈ ts, ∃ x ∈ times, t.p = 2 ^ roundExp x)
    (leB : ∀ x ∈ times, x ≤ B)
    (minimalExp : ∀ x ∈ times, ∀ j, x*m ≤ 2^j * (A*B) → roundExp x ≤ j)
    (pow : K ≤ 2^e)
    (ht : ∀ t ∈ ts, t.p ∣ D ∧ BatchKeys t.p D t.times.length ∧
       ∀ x ∈ t.times, x*m ≤ t.p*(C*(A*B)))
    (hn : BatchKeys 1 D groups.length)
    (hg : ∀ b ∈ groups, ∀ g ∈ b, GroupBound A W L g) :
    (∀ b ∈ groups, ∀ g ∈ b, RoundSchedule g (paint A g) A (W/A+L)) ∧
    (ts.map (fun t => t.times.sum)).sum + groups.length * groupTime A W L ≤
      min times.length (1+e) * (120*C*B + 120*(2*(C+1))*B) := by
  have g : m ≤ K*A := by
    rw [ha, Nat.mul_comm]
    exact (ceil_spec m K hk).1
  obtain ⟨td, te⟩ := type_count roundExp nd origin leB minimalExp g pow
  have few := key_count (by decide) (Nat.one_dvd _) hn
  rw [Nat.mul_one] at few
  refine transfer hk hkm ha hd hh hw hl ts groups td te ?_ few hg
  intro t h
  obtain ⟨div, keys, cost⟩ := ht t h
  obtain ⟨x, _, eq⟩ := origin t h
  have pos : 0 < t.p := by rw [eq]; exact Nat.pow_pos (by decide)
  exact ⟨key_count pos div keys, cost⟩

#print axioms verified_transfer

end FlowShop.Batching
