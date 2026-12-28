import BlockScan

namespace FlowShop.Multiscale
open Finset
noncomputable section

def wt (d : ℕ) : ℚ := 1 / (2*(d:ℚ)^2*2^((d+1)/2))

theorem class_sq {d : ℕ} (hd : 0 < d) :
    quota d * wt d ^ 2 ≤ (1 / (d:ℚ)^2) / 4 := by
  have le : (2:ℚ)^d ≤ ((2:ℚ)^((d+1)/2))^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold quota wt
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (sq_nonneg _))
    (sq_nonneg _)).trans_eq
  field_simp
  ring

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem square_sum {f : ℕ → ℚ} {n : ℕ}
    (unique : ∀ i < n, ∀ l < n, f i ≠ 0 → f l ≠ 0 → i = l) :
    (∑ i ∈ range n, f i)^2 = ∑ i ∈ range n, f i ^ 2 := by
  by_cases z : ∀ i < n, f i = 0
  · rw [sum_eq_zero (fun i hi => z i (mem_range.mp hi)), sum_eq_zero]
    · norm_num
    · intro i hi
      rw [z i (mem_range.mp hi)]
      norm_num
  obtain ⟨i,hi,ne⟩ : ∃ i < n, f i ≠ 0 := by
    by_contra! bad
    exact z bad
  have h : ∀ k ∈ range n, k ≠ i → f k = 0 := by
    intro k hk diff
    exact Classical.byContradiction fun bad => diff (unique k (mem_range.mp hk) i hi bad ne)
  rw [sum_eq_single_of_mem i (mem_range.mpr hi) h, sum_eq_single_of_mem i (mem_range.mpr hi)]
  intro k hk diff
  rw [h k hk diff]
  norm_num

/-- For a fixed path, row (x,k,a) contains its unique contribution
    on machine x, provided the exponent is k and the row label is a. -/
def term (e : ℕ → ℕ) (L b k : ℕ) (c : X → ℕ → ℚ) (label : X → ℕ → Y)
    (x : X) (a : Y) (i : ℕ) :=
  if block e L i = b ∧ e i = k ∧ label x i = a then c x i * wt (L-k) else 0

def entry (e : ℕ → ℕ) (n L b k : ℕ) (c : X → ℕ → ℚ) (label : X → ℕ → Y)
    (x : X) (a : Y) := ∑ i ∈ range n, term e L b k c label x a i

variable {c : X → ℕ → ℚ} {n L k : ℕ}

def Separated (c : X → ℕ → ℚ) (n : ℕ) :=
  ∀ x, ∀ i < n, ∀ l < n, c x i ≠ 0 → c x l ≠ 0 → i = l

omit [Fintype X] [Fintype Y] in
theorem entry_sq (sep : Separated c n) (e : ℕ → ℕ) (L b k : ℕ)
    (label : X → ℕ → Y) (x : X) (a : Y) :
    entry e n L b k c label x a ^ 2 = ∑ i ∈ range n, term e L b k c label x a i ^ 2 := by
  apply square_sum
  intro i hi l hl nz nz'
  exact sep x i hi l hl (fun z => nz (by simp [term,z])) (fun z => nz' (by simp [term,z]))

omit [Fintype X] in
theorem one_label (e : ℕ → ℕ) (L b k : ℕ)
    (label : X → ℕ → Y) (x : X) (i : ℕ) :
    ∑ a, term e L b k c label x a i ^ 2 =
      (if block e L i = b ∧ e i = k then 1 else 0) * (c x i ^ 2 * wt (L-k)^2) := by
  rw [sum_eq_single_of_mem (label x i) (mem_univ _)]
  · by_cases u : block e L i = b <;> by_cases v : e i = k <;>
      simp [u,v,term,mul_pow]
  · intro a _ ne
    simp [term,Ne.symm ne]

theorem one_class (sep : Separated c n) (norm : ∀ i < n, ∑ x, c x i ^ 2 ≤ 1)
    (e : ℕ → ℕ) (b : ℕ) (label : X → ℕ → Y) (hk : k < L) :
    ∑ x, ∑ a, entry e n L b k c label x a ^ 2 ≤ (1/((L-k:ℕ):ℚ)^2)/4 := by
  simp_rw [entry_sq sep]
  have inner (x : X) : ∑ a, ∑ i ∈ range n, term e L b k c label x a i ^ 2 =
      ∑ i ∈ range n, (if block e L i = b ∧ e i = k then 1 else 0) *
        (c x i^2 * wt (L-k)^2) := by
    rw [sum_comm]
    simp_rw [one_label]
  simp_rw [inner]
  rw [sum_comm]
  apply le_trans _ (class_sq (d:=L-k) (by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (count_bound e hk n b)) (sq_nonneg _))
  simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases h : block e L i = b ∧ e i = k
  · simp only [if_pos h,one_mul,← sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (norm i (mem_range.mp hi))
  · simp [h]

theorem reflected (L : ℕ) :
    ∑ k ∈ range L, ((1:ℚ)/((L-k:ℕ):ℚ)^2) = ∑ i ∈ range L, (1:ℚ)/((i:ℚ)+1)^2 := by
  apply sum_bij (fun k _ => L-k-1)
  · intro k hk
    rw [mem_range] at hk ⊢
    omega
  · intro i hi k hk e
    rw [mem_range] at hi hk
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨L-i-1, mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [mem_range] at hi
    have e : ((L-i-1:ℕ):ℚ)+1 = ((L-i:ℕ):ℚ) := by
      exact_mod_cast (show L-i-1+1 = L-i by omega)
    rw [e]

theorem column_norm (sep : Separated c n) (norm : ∀ i < n, ∑ x, c x i ^ 2 ≤ 1)
    (e : ℕ → ℕ) (L b : ℕ) (label : X → ℕ → Y) :
    ∑ r : Fin L × X × Y, entry e n L b r.1.val c label r.2.1 r.2.2 ^ 2 ≤ 1 := by
  simp only [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun k _ => one_class sep norm e b label k.isLt) ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => (1:ℚ)/((L-k:ℕ):ℚ)^2/4) L]
  simp only [div_eq_mul_inv,← sum_mul]
  have h := (reflected L).trans_le (reciprocal L)
  simp only [div_eq_mul_inv] at h
  have h' : 0 ≤ 2 * ((L:ℚ)+1)⁻¹ := by positivity
  linarith

end
end FlowShop.Multiscale
