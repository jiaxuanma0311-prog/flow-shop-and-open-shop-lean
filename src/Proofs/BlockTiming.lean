import BlockScan

/-! Reserve before shifting. A sign map is indexed first by level
    and then by block number. Stage r includes only shifts whose level
    is strictly above r, hence stage zero gives the final starts. -/
namespace FlowShop.Multiscale
open Finset FlowShop.Batching
noncomputable section

abbrev Flags := ℕ → ℕ → Bool

def delay (e : ℕ → ℕ) (σ : Flags) (r i j : ℕ) :=
  let b := block e (j+1) i
  (b+1)*2^(j+1) + if r ≤ j ∧ σ (j+1) b then 2^j else 0

def start (e : ℕ → ℕ) (σ : Flags) (H r i : ℕ) :=
  duration e i + ∑ j ∈ range H, delay e σ r i j

def columns (e : ℕ → ℕ) (L n : ℕ) := block e L n + 1

variable {e : ℕ → ℕ} {H i k n : ℕ}

theorem duration_step (e : ℕ → ℕ) (i : ℕ) :
    duration e (i+1) = duration e i + 2^e i := sum_range_succ _ _

theorem duration_mono (e : ℕ → ℕ) : Monotone (duration e) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [duration_step]
  exact Nat.le_add_right _ _

theorem before (e : ℕ → ℕ) (lt : i < k) : duration e i + 2^e i ≤ duration e k := by
  rw [← duration_step]
  exact duration_mono e lt

theorem delay_mono (e : ℕ → ℕ) (σ : Flags) (r j : ℕ) (le : i ≤ k) :
    delay e σ r i j ≤ delay e σ r k j := by
  have h := block_mono e (j+1) le
  unfold delay
  dsimp only
  rcases h.eq_or_lt with eq | lt
  · rw [eq]
  · have h1 := Nat.mul_le_mul_right (2^(j+1)) (Nat.succ_le_succ lt)
    rw [Nat.succ_mul (block e (j+1) i + 1)] at h1
    simp only [Nat.succ_eq_add_one] at h1
    rw [Nat.pow_succ] at h1 ⊢
    split_ifs <;> omega

theorem ordered (e : ℕ → ℕ) (σ : Flags) (H r : ℕ) (lt : i < k) :
    start e σ H r i + 2^e i ≤ start e σ H r k := by
  unfold start
  rw [Nat.add_right_comm]
  exact Nat.add_le_add (before e lt) (sum_le_sum fun j _ => delay_mono e σ r j lt.le)

theorem stamp_order (e : ℕ → ℕ) (σ : Flags) (H : ℕ) (lt : i < k) :
    stamp (start e σ H 0 i) (2^e i) < stamp (start e σ H 0 k) (2^e k) :=
  strict_stamps (by positivity) (by positivity) (ordered e σ H 0 lt)

theorem geometric (H : ℕ) : (∑ j ∈ range H, 2^j) + 1 = 2^H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,Nat.pow_succ]
    omega

def reserved (e : ℕ → ℕ) (H n : ℕ) :=
  ∑ j ∈ range H, columns e (j+1) n * 2^(j+1)

theorem reserve_bound (load : duration e n ≤ 2^H) : reserved e H n < 4*2^H := by
  simp only [reserved,columns,Nat.succ_mul,sum_add_distrib]
  have h := closed_bound e H n
  unfold closed at h
  have g : ∑ j ∈ range H, 2^(j+1) = (∑ j ∈ range H, 2^j) * 2 := by
    simp only [Nat.pow_succ,sum_mul]
  rw [g]
  have := geometric H
  omega

theorem column_bound (load : duration e n ≤ 2^H) :
    ∑ j ∈ range H, columns e (j+1) n < 2*2^H := by
  have low : (∑ j ∈ range H, columns e (j+1) n) * 2 ≤ reserved e H n := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega))
  have h := reserve_bound load
  omega

theorem horizon (load : duration e n ≤ 2^H) (σ : Flags) (r : ℕ) (hi : i < n) :
    start e σ H r i + 2^e i < 6*2^H := by
  have cost : (∑ j ∈ range H, delay e σ r i j) ≤ reserved e H n + (∑ j ∈ range H, 2^j) := by
    rw [reserved,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h := Nat.mul_le_mul_right (2^(j+1)) (Nat.succ_le_succ (block_mono e (j+1) hi.le))
    unfold delay columns
    dsimp only
    exact Nat.add_le_add h (by split <;> simp)
  have g := geometric H
  have r := reserve_bound load
  have u := before e hi
  unfold start
  omega

theorem shift {j : ℕ} (e : ℕ → ℕ) (σ : Flags) (hj : j < H) (i : ℕ) :
    start e σ H j i = start e σ H (j+1) i +
      if σ (j+1) (block e (j+1) i) then 2^j else 0 := by
  let x := if σ (j+1) (block e (j+1) i) then 2^j else 0
  have each (k : ℕ) :
      delay e σ j i k = delay e σ (j+1) i k + if k = j then x else 0 := by
    by_cases eq : k = j
    · subst k
      simp [x,delay]
    · simp only [delay,if_neg eq,add_zero, show j ≤ k ↔ j+1 ≤ k by omega]
  unfold start
  simp only [each,sum_add_distrib,sum_ite_eq',mem_range,hj,if_true,Nat.add_assoc]
  rfl

theorem causal {σ τ : Flags} {r : ℕ}
    (same : ∀ j, r < j → j ≤ H → ∀ b, σ j b = τ j b) (e : ℕ → ℕ) (i : ℕ) :
    start e σ H r i = start e τ H r i := by
  apply congrArg (duration e i + ·)
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  by_cases lt : r ≤ j
  · simp only [delay,same (j+1) (by omega) h]
  · simp [delay,lt]

end
end FlowShop.Multiscale
