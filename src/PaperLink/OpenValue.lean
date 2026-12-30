import T4.Decision

/-! Extract the value of a binary rational open-shop schedule. The two matrices
are read in the same order. Each comparison keeps just one of the two candidate
fractions, so neither normalization nor a common denominator is necessary. -/

namespace PaperLink.OpenShop
open FinalT4

abbrev Fraction := ℕ × ℕ
abbrev StartMatrix := List (List Fraction)

noncomputable def value (x : Fraction) : ℝ := (x.1 : ℝ) / x.2

def encodeStarts {D : Type} [Catalog D] (s : D → D → Fraction) : StartMatrix :=
  Catalog.ls.map fun i => Catalog.ls.map (s i)

def cells (a : Dense) (s : StartMatrix) : List (ℕ × Fraction) :=
  (a.zip s).flatMap fun r => r.1.zip r.2

private theorem zip_map {A B C : Type} (f : A → B) (g : A → C) (l : List A) :
    (l.map f).zip (l.map g) = l.map (fun i => (f i, g i)) := by
  induction l <;> simp_all

private theorem mem_cells {D : Type} [Catalog D] (P : D → D → ℕ) (s : D → D → Fraction)
    (z : ℕ × Fraction) :
    z ∈ cells (dense P) (encodeStarts s) ↔ ∃ i j, (P i j, s i j) = z := by
  simp only [cells, dense, encodeStarts, zip_map, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, h⟩
    rw [zip_map, List.mem_map] at h
    obtain ⟨j, _, he⟩ := h
    exact ⟨i, j, he⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨_, ⟨i, Catalog.mem i, rfl⟩, ?_⟩
    rw [zip_map, List.mem_map]
    exact ⟨j, Catalog.mem j, rfl⟩

/-- Empty operations do not affect the maximum. A malformed denominator
is replaced by one to make the scan total on arbitrary strings. -/
def finish (z : ℕ × Fraction) : Fraction :=
  if z.1 = 0 then (0, 1) else
    let d := max z.2.2 1
    (z.2.1 + z.1 * d, d)

def later (x y : Fraction) : Fraction :=
  if x.1 * y.2 ≤ y.1 * x.2 then y else x

/-- One bounded number of binary additions, multiplications, comparisons
and copies per cell. Charge quadratic schoolbook cost in the operand lengths. -/
def scan : List (ℕ × Fraction) → Fraction × ℕ
  | [] => ((0, 1), 8)
  | z :: zs =>
    let r := scan zs
    let y := finish z
    (later y r.1, r.2 + 64 * (digits z.1 + outputBits z.2 + outputBits y + outputBits r.1 + 8)^2)

private theorem finish_pos (z : ℕ × Fraction) : 0 < (finish z).2 := by
  unfold finish
  split
  · exact Nat.zero_lt_one
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

private theorem finish_value {p : ℕ} {x : Fraction} (hp : 0 < p) (hd : 0 < x.2) :
    value (finish (p, x)) = value x + p := by
  have hv : (x.2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  simp only [value, finish, if_neg hp.ne', max_eq_left (show 1 ≤ x.2 from hd), Nat.cast_add, Nat.cast_mul,
    add_div, mul_div_cancel_right₀ _ hv]

private theorem later_value {x y : Fraction} (hx : 0 < x.2) (hy : 0 < y.2) :
    value (later x y) = max (value x) (value y) := by
  have cmp : value x ≤ value y ↔ x.1 * y.2 ≤ y.1 * x.2 := by
    rw [value, value, div_le_div_iff₀ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy),
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  unfold later
  split
  · next h => exact (max_eq_right (cmp.mpr h)).symm
  · next h => exact (max_eq_left (le_of_not_ge (mt cmp.mp h))).symm

theorem scan_pos (l : List (ℕ × Fraction)) : 0 < (scan l).1.2 := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons z zs ih =>
    simp only [scan, later]
    split
    · exact ih
    · exact finish_pos z

theorem scan_le (l : List (ℕ × Fraction)) (C : ℝ) :
    value (scan l).1 ≤ C ↔ 0 ≤ C ∧ ∀ z ∈ l, value (finish z) ≤ C := by
  induction l with
  | nil => simp [scan, value]
  | cons z zs ih =>
    simp only [scan, later_value (finish_pos z) (scan_pos zs), max_le_iff, ih,
      List.forall_mem_cons]
    exact and_left_comm

/-- The dense binary representation of a schedule attaining the requested
approximation guarantee. Only the two promises of the reduction are used. -/
def ScheduleApprox (ρ : ℝ) (solve : Dense → StartMatrix) : Prop :=
  ∀ {D : Type} [Catalog D] [Fintype D] (P : D → D → ℕ), Balanced P →
    ∀ T : ℝ, (T = 6 ∨ T = 8) → RealBest P T →
    ∃ s : D → D → Fraction, solve (dense P) = encodeStarts s ∧
      (∀ i j, 0 < (s i j).2) ∧ RealSchedule P (ρ*T) (fun i j => value (s i j))

def extract (solve : Dense → StartMatrix) (a : Dense) : Fraction :=
  (scan (cells a (solve a))).1

theorem extract_approximates {ρ : ℝ} {solve : Dense → StartMatrix}
    (h : ScheduleApprox ρ solve) : Approximates ρ (extract solve) := by
  intro D _ _ P bal T ht opt
  obtain ⟨s, he, hd, hs⟩ := h P bal T ht opt
  let l := cells (dense P) (encodeStarts s)
  change 0 < (extract solve (dense P)).2 ∧
    RealFeasible P (value (extract solve (dense P))) ∧ value (extract solve (dense P)) ≤ ρ*T
  rw [extract, he]
  have hl := (scan_le l _).mp le_rfl
  refine ⟨scan_pos l, ⟨_, hl.1, hs.nonneg, ?_, hs.row, hs.col⟩, (scan_le l _).mpr ⟨hs.time, ?_⟩⟩
  · intro i j hp
    have hf := hl.2 (P i j, s i j) ((mem_cells P s _).mpr ⟨i, j, rfl⟩)
    exact (finish_value hp (hd i j)).symm.le.trans hf
  · intro z hz
    obtain ⟨i, j, rfl⟩ := (mem_cells P s _).mp hz
    by_cases hp : 0 < P i j
    · rw [finish_value hp (hd i j)]
      exact hs.fin i j hp
    · simpa [value, finish, Nat.eq_zero_of_not_pos hp] using hs.time


/-- Payload bits of the row-major matrix, with two terminators per entry
as in FinalT4.outputBits. Row boundaries follow from the input dimensions. -/
def scheduleBits (s : StartMatrix) : ℕ := (s.flatten.map outputBits).sum

private theorem bits_mem {x : Fraction} {l : List Fraction} (hx : x ∈ l) :
    outputBits x ≤ (l.map outputBits).sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with h|h
    · exact h ▸ Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem entry_bits {D : Type} [Catalog D] (s : D → D → Fraction) (i j : D) :
    outputBits (s i j) ≤ scheduleBits (encodeStarts s) := by
  apply bits_mem
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, Catalog.mem i, rfl⟩,
    List.mem_map.mpr ⟨j, Catalog.mem j, rfl⟩⟩

private theorem cells_length {D : Type} [Catalog D] [Fintype D]
    (P : D → D → ℕ) (s : D → D → Fraction) :
    (cells (dense P) (encodeStarts s)).length = (Fintype.card D)^2 := by
  rw [cells, dense, encodeStarts, zip_map, pow_two, ← catalog_length D]
  generalize Catalog.ls (A := D) = l
  suffices ∀ r : List D,
      ((r.map fun i => (l.map (P i), l.map (s i))).flatMap fun t => t.1.zip t.2).length =
        r.length * l.length from this l
  intro r
  induction r <;> simp_all [Nat.succ_mul, Nat.add_comm]

private theorem finish_bits {z : ℕ × Fraction} {b : ℕ}
    (hp : z.1 ≤ 4) (hx : outputBits z.2 ≤ b) : outputBits (finish z) ≤ 2 * (b+3) := by
  unfold outputBits at hx
  have hzero : digits 0 ≤ 0 := (digits_iff 0 0).mpr (by decide)
  have hone : digits 1 ≤ 1 := (digits_iff 1 1).mpr (by decide)
  simp only [outputBits, finish]
  split
  · change digits 0 + digits 1 + 2 ≤ _
    omega
  · let d := max z.2.2 1
    have hd : digits d ≤ b := by
      unfold d
      rcases le_total 1 z.2.2 with h | h
      · rw [max_eq_left h]
        omega
      · rw [max_eq_right h]
        omega
    have ha := (digits_iff z.2.1 b).mp (by omega)
    have hd' := (digits_iff d b).mp hd
    have hc : digits (z.2.1 + z.1*d) ≤ b+3 := by
      apply (digits_iff _ _).mpr
      have hm := Nat.mul_le_mul_right d hp
      rw [Nat.pow_add]
      omega
    change digits (z.2.1 + z.1*d) + digits d + 2 ≤ _
    omega

private theorem scan_bounds (l : List (ℕ × Fraction)) (b : ℕ)
    (h : ∀ z ∈ l, z.1 ≤ 4 ∧ outputBits z.2 ≤ b) :
    outputBits (scan l).1 ≤ 2*(b+3) ∧ (scan l).2 ≤ (l.length+1) * (4096*(b+3)^2) := by
  induction l with
  | nil =>
    have hzero : digits 0 ≤ 0 := (digits_iff 0 0).mpr (by decide)
    have hone : digits 1 ≤ 1 := (digits_iff 1 1).mpr (by decide)
    have hu : 1 ≤ (b+3)^2 := Nat.pow_pos (by omega)
    simp only [scan, List.length_nil, outputBits]
    omega
  | cons z zs ih =>
    obtain ⟨hp, hx⟩ := h z List.mem_cons_self
    obtain ⟨hy, ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hf := finish_bits hp hx
    have hp' : digits z.1 ≤ 3 := (digits_iff _ _).mpr (by omega)
    simp only [scan, List.length_cons]
    constructor
    · unfold later
      split
      · exact hy
      · exact hf
    · rw [Nat.succ_mul (zs.length+1)]
      apply Nat.add_le_add ht
      have hm : digits z.1 + outputBits z.2 + outputBits (finish z) +
          outputBits (scan zs).1 + 8 ≤ 8*(b+3) := by omega
      apply (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hm 2)).trans
      rw [Nat.mul_pow, ← Nat.mul_assoc]


/-- The source solver pays for emitting its schedule. The extra costs cover
row delimiters, the scan (including cell access), and the final value. -/
def timedValue (solve : Dense → StartMatrix × ℕ) (a : Dense) : Fraction × ℕ :=
  let r := solve a
  let t := scan (cells a r.1)
  (t.1, r.2 + 8*(a.length+1) + t.2 + outputBits t.1)

theorem timedValue_bits (solve : Dense → StartMatrix × ℕ) (a : Dense) :
    outputBits (timedValue solve a).1 ≤ (timedValue solve a).2 :=
  Nat.le_add_left _ _

private theorem polynomial_bound {n t c d : ℕ} (ht : t ≤ c*(n+1)^d) :
    t + 8*(n+1) + (n^2+1)*(4096*(t+3)^2) + 2*(t+3) ≤
      (4112*(c+3)^2)*(n+1)^(2+d*2) := by
  have hn : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) (n+1)
  have hn' : n^2+1 ≤ (n+1)^2 := by
    rw [pow_two, pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega
  have ht' : t+3 ≤ (t+3)^2 := Nat.le_self_pow (by decide) (t+3)
  have h₁ : (t+3)^2 ≤ (n+1)^2 * (t+3)^2 :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))
  have h₂ := Nat.le_mul_of_pos_right ((n+1)^2) (Nat.pow_pos (show 0 < t+3 by omega) (n := 2))
  have hx := Nat.mul_le_mul_right (4096*(t+3)^2) hn'
  rw [Nat.mul_left_comm ((n+1)^2) 4096] at hx
  apply le_trans (b := 4112*((n+1)^2*(t+3)^2)) (by omega)
  have hct : t+3 ≤ (c+3)*(n+1)^d := by
    rw [Nat.add_mul]
    exact Nat.add_le_add ht (Nat.le_mul_of_pos_right 3 (Nat.pow_pos (Nat.succ_pos _)))
  apply le_trans (Nat.mul_le_mul_left 4112
    (Nat.mul_le_mul_left ((n+1)^2) (Nat.pow_le_pow_left hct 2)))
  rw [Nat.mul_pow, Nat.pow_add (n+1) 2, Nat.pow_mul (n+1) d,
    Nat.mul_left_comm ((n+1)^2) ((c+3)^2), ← Nat.mul_assoc]

theorem timedValue_fast {ρ : ℝ} {c d : ℕ} {solve : Dense → StartMatrix × ℕ}
    (qual : ScheduleApprox ρ (fun a => (solve a).1))
    (fast : FastOnPromise solve c d)
    (bits : ∀ a, scheduleBits (solve a).1 ≤ (solve a).2) :
    FastOnPromise (timedValue solve) (4112*(c+3)^2) (2+d*2) := by
  intro D cat ft P bal opt
  obtain ⟨T, ht, hbest⟩ : ∃ T : ℝ, (T = 6 ∨ T = 8) ∧ RealBest P T := by
    exact opt.elim (fun h => ⟨6, Or.inl rfl, h⟩) (fun h => ⟨8, Or.inr rfl, h⟩)
  obtain ⟨s, he, _⟩ := qual P bal T ht hbest
  change (solve (dense P)).1 = encodeStarts s at he
  have hb := bits (dense P)
  rw [he] at hb
  have h := scan_bounds (cells (dense P) (encodeStarts s)) (solve (dense P)).2 (by
    intro z hz
    obtain ⟨i, j, rfl⟩ := (mem_cells P s _).mp hz
    exact ⟨bal.bound i j, (entry_bits s i j).trans hb⟩)
  rw [cells_length] at h
  have hn : (dense P).length = Fintype.card D := by rw [dense, List.length_map, catalog_length]
  simp only [timedValue, he, hn]
  apply le_trans _ (polynomial_bound (fast P bal opt))
  exact Nat.add_le_add (Nat.add_le_add_left h.2 _) h.1

/-- The explicit rational schedule interface suffices for the already
verified decision algorithm. No value oracle is required. -/
theorem schedule_to_sat {n m : ℕ} (f : Formula (Fin n) (Fin m)) {ρ : ℝ} {c d : ℕ}
    (solve : Dense → StartMatrix × ℕ) (lo : 1 ≤ ρ) (lt : ρ < 4/3)
    (qual : ScheduleApprox ρ (fun a => (solve a).1))
    (fast : FastOnPromise solve c d)
    (bits : ∀ a, scheduleBits (solve a).1 ≤ (solve a).2) :
    ((runSAT f (runBelow (timedValue solve))).1 = true ↔ SAT f) ∧
    (runSAT f (runBelow (timedValue solve))).2 ≤
      (10^14 + (32*(4112*(c+3)^2+1))*1000^(2+d*2) + 4) * (m+n+1)^(4+(2+d*2)) :=
  approximation_to_sat f (timedValue solve) lo lt
    (extract_approximates (ρ := ρ) (solve := fun a => (solve a).1) qual)
    (timedValue_fast (ρ := ρ) (solve := solve) qual fast bits) (timedValue_bits solve)

end PaperLink.OpenShop

