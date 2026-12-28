import BatchWindows

/-! A sorted coefficient grouping turns per-row signing bounds into
    bounds on all half-open windows. Only the two boundary rows pay
    their full load. -/
namespace FlowShop.Windows
open Finset FlowShop.Batching
noncomputable section

variable {I : Type} [Fintype I]
variable {w s : I → ℕ} {row : I → ℕ} {σ : I → Bool} {d R : ℕ}

def fiber (row : I → ℕ) (a : ℕ) := univ.filter (fun i => row i = a)

structure Rows (w s row : I → ℕ) (σ : I → Bool) (d R : ℕ) : Prop where
  sorted : ∀ i k, s i < s k → row i ≤ row k
  upper : ∀ a, ∑ i ∈ fiber row a, w i ≤ (threshold d+1)*R
  full : ∀ i k, row i < row k → threshold d * R ≤ ∑ j ∈ fiber row (row i), w j
  sign : ∀ a b, d^2 * (∑ i ∈ fiber row a, side w σ b i) ≤
    d^2 * (∑ i ∈ fiber row a, side w σ (!b) i) + threshold d * R

def selected (s : I → ℕ) (t h : ℤ) :=
  univ.filter (fun i => t ≤ (s i:ℤ) ∧ (s i:ℤ) < t+h)

theorem fiber_load (w s row : I → ℕ) (t h : ℤ) : load w s t h =
    ∑ a ∈ (selected s t h).image row,
      ∑ i ∈ (selected s t h).filter (fun j => row j = a), w i := by
  rw [sum_fiberwise_of_maps_to (g:=row) (fun i hi => mem_image_of_mem row hi)]
  rw [selected, sum_filter]
  rfl

theorem inside (g : Rows w s row σ d R) (t h : ℤ)
    (a : ℕ) {i k : I} (lo : i ∈ selected s t h) (hi : k ∈ selected s t h)
    (left : row i < a) (right : a < row k) :
    (selected s t h).filter (fun j => row j = a) = fiber row a := by
  ext j
  simp only [selected, fiber, mem_filter, mem_univ, true_and]
  refine ⟨fun h => h.2, fun e => ⟨?_,e⟩⟩
  have low : s i ≤ s j := le_of_not_gt fun bad => by
    have := g.sorted j i bad
    omega
  have high : s j ≤ s k := le_of_not_gt fun bad => by
    have := g.sorted k j bad
    omega
  have a1 := (mem_filter.mp lo).2
  have a2 := (mem_filter.mp hi).2
  omega

theorem rows_window (g : Rows w s row σ d R) (t h : ℤ) (b : Bool) :
    d^2*load (side w σ b) s t h ≤ d^2*load (side w σ (!b)) s t h +
      load w s t h + d^2*(2*(threshold d+1))*R := by
  let X := selected s t h
  let Y := X.image row
  let part := fun (v : I → ℕ) (a : ℕ) => ∑ i ∈ X.filter (fun j => row j = a), v i
  rw [fiber_load _ _ row,fiber_load _ _ row,fiber_load _ _ row]
  change d^2 * (∑ a ∈ Y, part (side w σ b) a) ≤
    d^2 * (∑ a ∈ Y, part (side w σ (!b)) a) + (∑ a ∈ Y, part w a) +
    d^2*(2*(threshold d+1))*R
  by_cases empty : Y = ∅
  · simp [empty]
  have ne := nonempty_iff_ne_empty.mpr empty
  let l := Y.min' ne
  let r := Y.max' ne
  have lm : l ∈ Y := min'_mem _ ne
  have rm : r ∈ Y := max'_mem _ ne
  obtain ⟨i,hi,ei⟩ := mem_image.mp lm
  obtain ⟨k,hk,ek⟩ := mem_image.mp rm
  let cost := d^2 * ((threshold d+1)*R)
  have per (a) (ha : a ∈ Y) :
      d^2 * part (side w σ b) a ≤ d^2 * part (side w σ (!b)) a + part w a +
        (if a = l then cost else 0) + (if a = r then cost else 0) := by
    have bd : d^2 * part (side w σ b) a ≤ cost := by
      apply Nat.mul_le_mul_left
      apply le_trans _ (g.upper a)
      apply le_trans (sum_le_sum (g:=w) ?_)
      · apply sum_le_sum_of_subset
        exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
      · intro j _
        unfold side
        split <;> simp
    have la : l ≤ a := min'_le _ _ ha
    have ar : a ≤ r := le_max' _ _ ha
    by_cases al : a = l
    · rw [if_pos al]; omega
    by_cases az : a = r
    · rw [if_pos az]; omega
    have inside' := inside g t h a hi hk (by omega) (by omega)
    obtain ⟨j,_,ej⟩ := mem_image.mp ha
    have full := g.full j k (by omega)
    rw [ej] at full
    have ok := g.sign a b
    unfold part X
    rw [inside']
    omega
  have total := sum_le_sum per
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', lm, rm, if_true] at total
  have eq : d^2*(2*(threshold d+1))*R = cost + cost := by unfold cost; ring
  rw [eq]
  omega

theorem rows_signed (g : Rows w s row σ d R) (p : ℕ) :
    Signed w s σ p d R :=
  fun t b => rows_window g t _ b

omit [Fintype I] in
theorem tail {s : ℕ → I → ℕ} {σ : ℕ → I → Bool} {H : ℕ}
    (shifts : ∀ j, j < H → ∀ i, s j i = s (j+1) i + if σ (j+1) i then 2^j else 0)
    (k : ℕ) (h : k ≤ H) (i : I) :
    s k i ≤ s 0 i ∧ s 0 i < s k i + 2^k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have a := ih (by omega)
    have e := shifts j h i
    rw [Nat.pow_succ]
    split at e <;> omega

/-- One common scale index for all nominal durations. The calling
    algorithm reserves the starts at stage H and chooses one bit per
    block at stages H,...,1. A duration of 2^k is covered even when
    k = H, in which case no discrepancy test is needed. -/
theorem dyadic_batch {k H : ℕ} (hk : k ≤ H) (w : I → ℕ) (R : ℕ)
    (s : ℕ → I → ℕ) (σ : ℕ → I → Bool) (row : ℕ → I → ℕ)
    (capacity : 2^k * (∑ i, w i) ≤ 2^H * R)
    (shifts : ∀ j, j < H → ∀ i, s j i = s (j+1) i + if σ (j+1) i then 2^j else 0)
    (groups : ∀ j, k < j → j ≤ H → Rows w (s j) (row j) (σ j) (j-k) R)
    (z : ℕ) : batch w (s 0) (2^k) z ≤ (8*(G+1))*R := by
  let n := H-k
  have cap : (∑ i, w i) ≤ 2^n*R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hk]
    exact capacity
  refine batch_cost (Nat.pow_pos (by decide)) (fun d => s (k+d))
    (fun d => σ (k+d)) cap ?_ ?_ (tail shifts k hk) z
  · intro d hd le i
    have eq := shifts (k+(d-1)) (by unfold n at le; omega) i
    rw [show k+(d-1)+1 = k+d by omega,Nat.pow_add,Nat.mul_comm (2^k)] at eq
    exact eq
  · intro d hd le
    have g := groups (k+d) (by omega) (by unfold n at le; omega)
    rw [Nat.add_sub_cancel_left] at g
    exact rows_signed g _

theorem rows_charge (g : Rows w s row σ d R) :
    ((univ.image row).card - 1) * (threshold d * R) ≤ ∑ i, w i := by
  let Y := univ.image row
  by_cases hy : Y = ∅
  · change (Y.card-1) * _ ≤ _
    simp [hy]
  have h := nonempty_iff_ne_empty.mpr hy
  let last := Y.max' h
  have hl : last ∈ Y := Y.max'_mem h
  obtain ⟨k,_,ek⟩ := mem_image.mp hl
  have lower (a) (ha : a ∈ Y.erase last) :
      threshold d * R ≤ ∑ i ∈ fiber row a, w i := by
    obtain ⟨na,mem⟩ := mem_erase.mp ha
    have lt : a < last := lt_of_le_of_ne (le_max' _ _ mem) na
    obtain ⟨i,_,ei⟩ := mem_image.mp mem
    rw [← ei]
    exact g.full i k (by omega)
  have q := sum_le_sum lower
  rw [sum_const, card_erase_of_mem hl, nsmul_eq_mul] at q
  have eq : (∑ a ∈ Y, ∑ i ∈ fiber row a, w i) = ∑ i, w i :=
    sum_fiberwise_of_maps_to (g:=row) (fun i hi => mem_image_of_mem row hi) w
  exact q.trans ((sum_le_sum_of_subset (erase_subset _ _)).trans_eq eq)

theorem row_count (g : Rows w s row σ d R) {p D : ℕ} (hp : 0 < p)
    (hd : 0 < d) (hr : 0 < R) (cap : p * (∑ i, w i) ≤ D*R) :
    (univ.image row).card ≤ 1 + D / (p*threshold d) := by
  have hm : 0 < threshold d := by
    unfold threshold
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hd)) (Nat.pow_pos (by decide))
  have h : ((univ.image row).card - 1) ≤ D / (p*threshold d) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp hm)).mpr
    apply Nat.le_of_mul_le_mul_right _ hr
    exact le_trans (le_of_eq (by ac_rfl))
      ((Nat.mul_le_mul_left p (rows_charge g)).trans cap)
  omega

end
end FlowShop.Windows
