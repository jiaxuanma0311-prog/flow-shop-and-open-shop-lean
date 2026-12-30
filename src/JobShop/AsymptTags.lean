import JobShop.AsymptGrid
import JobShop.Asympt
import JobShop.Code

/-! A pass, a meeting, and one bit for every comparison there. This type
does not contain the candidate, job, or group index. -/
namespace JS.Asympt
open Finset
open scoped Classical
noncomputable section

abbrev Tag (m g : ℕ) (Q : ZMod g × ZMod g → Type) :=
  Fin (m*g) × (Σ s, Q s → ZMod 2)

def tagBase (m B : ℕ) := m * (2^3) * 2^B

variable {m g M d B : ℕ} {A : ℝ}

lemma tag_estimate (m B : ℕ) {k : ℕ} (hk : 0 < k) (hg : g ≤ k) :
    m*g*(g^2 * 2^(B*k)) ≤ tagBase m B ^ k := by
  have hm := Nat.le_self_pow hk.ne' m
  have hp := hg.trans (Nat.lt_pow_self (a:=2) (n:=k) (by decide)).le
  calc
    _ = m * g^3 * (2^B)^k := by rw [pow_mul]; ring
    _ ≤ m^k * (2^k)^3 * (2^B)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp 3))
    _ = _ := by
      rw [tagBase, mul_pow, mul_pow, ← pow_mul, ← pow_mul (2:ℕ) 3 k, mul_comm k 3]

section
variable [NeZero g] (Q : ZMod g × ZMod g → Type) [∀ s, Fintype (Q s)]

theorem tag_count (m : ℕ) (hd : 0 < d) (h : g^(12*d) ≤ M)
    (hQ : ∀ s, Fintype.card (Q s) * g^2 ≤ B*M) :
    Fintype.card (Tag m g Q) ≤ tagBase m B ^ depth M g := by
  have hg := NeZero.pos g
  have hl := (Nat.le_self_pow (by decide : 2 ≠ 0) g).trans (depth_lower hd hg h)
  have hq (s) : Fintype.card (Q s) ≤ B * depth M g := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < g^2)
    rw [mul_assoc]
    exact (hQ s).trans (Nat.mul_le_mul_left _ ((depth_le hg).mp le_rfl))
  unfold Tag
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  apply le_trans _ (tag_estimate m B (hg.trans_le hl) hl)
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _s : ZMod g × ZMod g, 2^(B*depth M g) := by
      apply sum_le_sum
      intro s _
      rw [Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right (by decide) (hq s)
    _ = _ := by simp [Fintype.card_prod,ZMod.card,sq]

theorem code_family (m : ℕ) (hd : 0 < d) (h : g^(12*d) ≤ M)
    (hQ : ∀ s, Fintype.card (Q s) * g^2 ≤ B*M)
    (hA : 1 ≤ A) (hl : 2*(tagBase m B : ℝ)*A*Real.exp 1^2 < (g:ℝ)) :
    ∃ code : Tag m g Q → Code.OrderOf (nextPower ⌈A*g⌉₊ * depth M g),
      ∀ x y, x ≠ y → Code.Apart (depth M g) (code x) (code y) := by
  have hg := NeZero.pos g
  have hk := lt_of_lt_of_le (by positivity : 0 < g^2) (depth_lower hd hg h)
  apply Code.family
  apply Code.enough hk rfl (by positivity : (0:ℝ) ≤ tagBase m B) _
    (code_gap hd hg h hA (by positivity) hl)
  exact_mod_cast tag_count Q m hd h hQ
end

/-- A common finite threshold suffices for the list allocation and code selection.
Use t = Assign.Limit D m d, B = Assign.queryFactor D m d, A = 4m/η. -/
def threshold (m d D t B : ℕ) (A : ℝ) :=
  (1 + max (max t (2*D)) ⌈2*(tagBase m B : ℝ)*A*Real.exp 1^2⌉₊ * m.factorial)^(12*d)

theorem parameters {t D : ℕ} (hd : 0 < d) (hM : 0 < M) (hA : 1 ≤ A)
    (h : threshold m d D t B A ≤ M) :
    let r := gridSize m d M
    (∃ b, r = 1 + b * m.factorial) ∧ 0 < r ∧ t ≤ r ∧
      2*D*(r^d)^6 ≤ M ∧ r^(12*d) ≤ M ∧
      2*(tagBase m B : ℝ)*A*Real.exp 1^2 < (r:ℝ) ∧
      ((nextPower ⌈A*r⌉₊ * depth M r : ℕ) : ℝ) ≤ 4*A*((M:ℝ)/r) := by
  let r := gridSize m d M
  have hr := grid_pos m d M
  have hp := grid_power m d hM
  have hu := grid_large hd h
  have hu' := (le_max_left _ _).trans hu.le
  have h2 := (le_max_right _ _).trans hu'
  refine ⟨grid_congr _ _ _, hr, (le_max_left _ _).trans hu', grid_prefix_bound hd hr hp h2,
    hp, ?_, q_bound hd hr hp hA⟩
  exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr ((le_max_right _ _).trans_lt hu))

theorem budget {N C : ℝ} {c : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : 4 ≤ N)
    (hpcp : (M:ℝ) ≤ C * N * Real.logb 2 N ^ c) (m : ℕ) :
    (M:ℝ) / gridSize m d M * Real.logb 2 M ≤
      capTwo C (1+m.factorial) d c * N ^ (1 - 1/(24*(d:ℝ))) :=
  exponent_bound_two hd (by positivity) hN (by exact_mod_cast hM)
    (by exact_mod_cast grid_pos m d M) hpcp (grid_root m M hd)

end
end JS.Asympt
