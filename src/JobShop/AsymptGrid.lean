import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer parameter choices for the modular incidence grid and the code. -/
namespace JS.Asympt
variable {m M d t g D : ℕ}

/-- The search uses only integer arithmetic. -/
def gridSize (m d M : ℕ) : ℕ :=
  1 + Nat.findGreatest (fun t => (1 + t * m.factorial)^(12*d) ≤ M) M * m.factorial

theorem grid_congr (m d M : ℕ) : ∃ t, gridSize m d M = 1 + t * m.factorial := ⟨_,rfl⟩
theorem grid_pos (m d M : ℕ) : 0 < gridSize m d M := by unfold gridSize; omega

theorem grid_power (m d : ℕ) (hM : 0 < M) : (gridSize m d M)^(12*d) ≤ M :=
  Nat.findGreatest_spec (P := fun t => (1+t*m.factorial)^(12*d) ≤ M)
    (Nat.zero_le M) (by simpa using hM)

theorem grid_max (hd : 0 < d) (h : (1+t*m.factorial)^(12*d) ≤ M) :
    1+t*m.factorial ≤ gridSize m d M := by
  have hfac := Nat.factorial_pos m
  have h1 : t ≤ 1+t*m.factorial := by nlinarith
  have h2 := Nat.le_self_pow (show 12*d ≠ 0 by omega) (1+t*m.factorial)
  have ht := Nat.le_findGreatest (P := fun t => (1+t*m.factorial)^(12*d) ≤ M)
    (h1.trans (h2.trans h)) h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1

theorem grid_large (hd : 0 < d) (h : (1+t*m.factorial)^(12*d) ≤ M) :
    t < gridSize m d M := by
  have hfac := Nat.factorial_pos m
  exact lt_of_lt_of_le (by nlinarith) (grid_max hd h)

theorem grid_next (m M : ℕ) (hd : 0 < d) :
    M < (gridSize m d M + m.factorial)^(12*d) := by
  obtain ⟨t,ht⟩ := grid_congr m d M
  by_contra! h
  have hh : (1+(t+1)*m.factorial)^(12*d) ≤ M := by
    rwa [show 1+(t+1)*m.factorial=gridSize m d M + m.factorial by rw [ht]; ring]
  have hle := grid_max hd hh
  rw [ht, add_mul, one_mul] at hle
  have := Nat.factorial_pos m
  omega

theorem grid_root (m M : ℕ) (hd : 0 < d) :
    (M:ℝ) ^ (1 / (12*(d:ℝ))) ≤ (1+(m.factorial:ℝ)) * (gridSize m d M:ℝ) := by
  let g := gridSize m d M
  have hg : (1:ℝ) ≤ g := by exact_mod_cast grid_pos m d M
  have hnext : (M:ℝ) ≤ ((g:ℝ)+m.factorial)^(12*d) := by
    exact_mod_cast (grid_next m M hd).le
  calc
    _ ≤ (((g:ℝ)+m.factorial)^(12*d)) ^ (1 / (12*(d:ℝ))) :=
      Real.rpow_le_rpow (by positivity) hnext (by positivity)
    _ = (g:ℝ) + m.factorial := by
      rw [one_div, ← show ((12*d:ℕ):ℝ) = 12*(d:ℝ) by push_cast; rfl]
      exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    _ ≤ (1+(m.factorial:ℝ)) * g := by
      linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) m.factorial)]

theorem grid_prefix_bound (hd : 0 < d) (hg : 0 < g)
    (h : g^(12*d) ≤ M) (hD : 2*D ≤ g) : 2*D*(g^d)^6 ≤ M := by
  calc
    _ ≤ g * (g^d)^6 := Nat.mul_le_mul_right _ hD
    _ = g^(d*6+1) := by rw [pow_succ g (d*6), pow_mul, mul_comm]
    _ ≤ _ := (Nat.pow_le_pow_right hg (by omega : d*6+1 ≤ 12*d)).trans h

/-- Both assignment side conditions hold past a single integer threshold. -/
theorem grid_for_lists (hd : 0 < d) (hM : 0 < M)
    (h : (1+max t (2*D)*m.factorial)^(12*d) ≤ M) :
    t ≤ gridSize m d M ∧ 2*D*((gridSize m d M)^d)^6 ≤ M := by
  have h1 := (grid_large hd h).le
  exact ⟨(le_max_left _ _).trans h1, grid_prefix_bound hd (grid_pos m d M)
    (grid_power m d hM) ((le_max_right _ _).trans h1)⟩

/-- Integral ceiling of M/g² for g>0. -/
def depth (M g : ℕ) : ℕ := (M+g^2-1)/g^2

lemma depth_le {k : ℕ} (hg : 0 < g) : depth M g ≤ k ↔ M ≤ k*g^2 := by
  rw [depth, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity : 0 < g^2), Nat.succ_mul]
  have : 0 < g^2 := by positivity
  omega

lemma depth_eq (M : ℕ) (hg : 0 < g) : depth M g = ⌈(M:ℝ) / g^2⌉₊ := by
  suffices ∀ k, depth M g ≤ k ↔ ⌈(M:ℝ) / g^2⌉₊ ≤ k by
    exact le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro k
  rw [depth_le hg, Nat.ceil_le, div_le_iff₀ (by positivity : 0 < (g:ℝ)^2)]
  exact_mod_cast Iff.rfl

lemma depth_lower (hd : 0 < d) (hg : 0 < g) (h : g^(12*d) ≤ M) :
    g^2 ≤ depth M g := by
  have h1 := (Nat.pow_le_pow_right hg (by omega : 4 ≤ 12*d)).trans h
  have h2 := (depth_le (M:=M) hg).mp (le_refl _)
  apply le_of_mul_le_mul_right _ (show 0 < g^2 by positivity)
  rw [← pow_add]
  exact h1.trans h2

lemma depth_upper (hd : 0 < d) (hg : 0 < g) (h : g^(12*d) ≤ M) :
    (depth M g : ℝ) ≤ 2 * ((M:ℝ) / g^2) := by
  have h1 : (1:ℝ) ≤ (M:ℝ) / g^2 := by
    rw [le_div_iff₀ (by positivity : 0 < (g:ℝ)^2), one_mul]
    exact_mod_cast (Nat.pow_le_pow_right hg (by omega : 2 ≤ 12*d)).trans h
  rw [depth_eq M hg]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (M:ℝ) / g^2)]

def nextPower (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

theorem power_lower (x : ℝ) : x ≤ (nextPower ⌈x⌉₊ : ℝ) :=
  Nat.ceil_le.mp (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem power_minimal {x : ℝ} (b : ℕ) (h : x ≤ (2:ℝ)^b) :
    nextPower ⌈x⌉₊ ≤ 2^b := by
  have h1 : ⌈x⌉₊ ≤ 2^b := Nat.ceil_le.mpr (by exact_mod_cast h)
  have h2 := Nat.clog_mono_right 2 h1
  rw [Nat.clog_pow 2 b (by decide)] at h2
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h2

theorem power_upper {x : ℝ} (hx : 1 ≤ x) :
    (nextPower ⌈x⌉₊ : ℝ) < 2*x := by
  unfold nextPower
  cases h : Nat.clog 2 ⌈x⌉₊ with
  | zero => push_cast; linarith
  | succ b =>
    have hsmall : (2:ℝ)^b < x := by
      by_contra! hc
      have he := power_minimal b hc
      rw [nextPower,h,pow_succ] at he
      have hp : 0 < (2:ℕ)^b := by positivity
      omega
    rw [pow_succ]
    push_cast
    linarith

theorem q_bound {A : ℝ} (hd : 0 < d) (hg : 0 < g) (h : g^(12*d) ≤ M)
    (hA : 1 ≤ A) :
    ((nextPower ⌈A*g⌉₊ * depth M g : ℕ) : ℝ) ≤ 4*A*((M:ℝ)/g) := by
  have hA0 : 0 < A := by linarith
  have hx := one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hg : (1:ℝ) ≤ g)
  rw [Nat.cast_mul]
  apply (mul_le_mul (power_upper hx).le (depth_upper hd hg h) (by positivity) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

theorem code_gap {A c : ℝ} (hd : 0 < d) (hg : 0 < g) (h : g^(12*d) ≤ M)
    (hA : 1 ≤ A) (hc : 0 ≤ c) (hl : 2*c*A*Real.exp 1 ^ 2 < (g:ℝ)) :
    c * (nextPower ⌈A*g⌉₊ : ℝ) * Real.exp 1 ^ 2 < (depth M g : ℝ) := by
  have hx := one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hg : (1:ℝ) ≤ g)
  calc
    _ ≤ c * (2*(A*g)) * Real.exp 1 ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (power_upper hx).le hc) (by positivity)
    _ = 2*c*A*Real.exp 1 ^ 2 * g := by ring
    _ < (g:ℝ) * g := mul_lt_mul_of_pos_right hl (by positivity)
    _ ≤ _ := by rw [← sq]; exact_mod_cast depth_lower hd hg h

end JS.Asympt
