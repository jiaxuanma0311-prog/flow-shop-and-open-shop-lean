import BatchLoad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Exact window loads. Signed discrepancies are separated from the
    choice of the worst window, scaling and final stamp coverage. -/
namespace FlowShop.Windows
open Finset FlowShop.Batching
noncomputable section

variable {I : Type} [Fintype I]

def load (w s : I → ℕ) (t h : ℤ) :=
  ∑ i, if t ≤ (s i:ℤ) ∧ (s i:ℤ) < t+h then w i else 0

theorem load_le (w s : I → ℕ) (t h : ℤ) : load w s t h ≤ ∑ i, w i := by
  apply sum_le_sum
  intro i _
  split <;> simp

theorem peak_exists (w s : I → ℕ) (h : ℤ) : ∃ k : ℕ, ∀ t, load w s t h ≤ k :=
  ⟨_,fun t => load_le w s t h⟩

def peak (w s : I → ℕ) (h : ℤ) := by
  classical
  exact Nat.find (peak_exists w s h)

theorem le_peak (w s : I → ℕ) (t h : ℤ) : load w s t h ≤ peak w s h := by
  classical
  exact Nat.find_spec (peak_exists w s h) t

theorem peak_attained (w s : I → ℕ) (h : ℤ) : ∃ t, load w s t h = peak w s h := by
  classical
  by_contra! bad
  have smaller : ∀ t, load w s t h ≤ peak w s h - 1 := by
    intro t
    have ne := bad t
    have le := le_peak w s t h
    omega
  have a : peak w s h ≤ peak w s h - 1 := Nat.find_min' (peak_exists w s h) smaller
  have z := smaller 0
  have nz := bad 0
  omega

def side (w : I → ℕ) (σ : I → Bool) (b : Bool) (i : I) :=
  if σ i = b then w i else 0

theorem split_sign (w s : I → ℕ) (σ : I → Bool) (t h : ℤ) :
    load (side w σ true) s t h + load (side w σ false) s t h = load w s t h := by
  unfold load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : t ≤ (s i:ℤ) ∧ (s i:ℤ) < t+h <;> cases e : σ i <;> simp [side,e,a]

theorem adjacent (w s : I → ℕ) (t h : ℤ) (pos : 0 ≤ h) :
    load w s (t-h) h + load w s t h = load w s (t-h) (2*h) := by
  unfold load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem moved {w s r : I → ℕ} {σ : I → Bool} {h : ℕ}
    (move : ∀ i, r i = s i + if σ i then h else 0) (t : ℤ) :
    load w r t h =
      load (side w σ true) s (t-h) h + load (side w σ false) s t h := by
  unfold load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : σ i <;> simp only [move,e,side,if_true,Bool.false_eq_true,if_false,
    Bool.true_eq_false] <;> split_ifs <;> omega

def width (p d : ℕ) := 2^d*p

def normalized (w : I → ℕ) (s : ℕ → I → ℕ) (p n d : ℕ) :=
  2^(n-d) * peak w (s d) (width p d)

theorem cancel (w : I → ℕ) (s : ℕ → I → ℕ) (p : ℕ) {n d : ℕ} (le : d ≤ n) :
    2^d * normalized w s p n d = 2^n * peak w (s d) (width p d) := by
  rw [normalized,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le]

def Signed (w s : I → ℕ) (σ : I → Bool) (p d R : ℕ) :=
  ∀ (t : ℤ) (b : Bool),
    d^2 * load (side w σ b) s t (width p (d-1)) ≤
      d^2 * load (side w σ (!b)) s t (width p (d-1)) +
        load w s t (width p (d-1)) + d^2*(2*(threshold d+1))*R

theorem scale_sign {d l r R : ℕ} (k : ℕ)
    (h : d^2*l ≤ d^2*r + (l+r) + d^2*(2*(threshold d+1))*R) :
    d^2 * (k*l) ≤ d^2*(k*r) + (k*l+k*r) + d^2*(2*(threshold d+1))*(k*R) := by
  have a := Nat.mul_le_mul_left k h
  rw [Nat.mul_add k,Nat.mul_add k,Nat.mul_add k] at a
  rw [Nat.mul_left_comm k (d^2),Nat.mul_left_comm k (d^2),
    Nat.mul_left_comm k (d^2*(2*(threshold d+1)))] at a
  exact a

theorem step {w : I → ℕ} {s : ℕ → I → ℕ} {σ : I → Bool} {p d n R : ℕ}
    (hd : 0 < d) (dn : d ≤ n)
    (move : ∀ i, s (d-1) i = s d i + if σ i then width p (d-1) else 0)
    (sign : Signed w (s d) σ p d R) :
    WindowStep (normalized w s p n) (2^n*R) d := by
  let h := width p (d-1)
  have eq : (width p d:ℤ) = 2*(h:ℤ) := by
    have hn : width p d = 2*h := by
      unfold h width
      rw [← Nat.mul_assoc,← Nat.pow_succ',show (d-1).succ=d by omega]
    exact_mod_cast hn
  obtain ⟨t, attained⟩ := peak_attained w (s (d-1)) (h:ℤ)
  let L := fun b => load (side w σ b) (s d) (t-h) h
  let U := fun b => load (side w σ b) (s d) t h
  refine ⟨2^n*L true,2^n*L false,2^n*U true,2^n*U false,?_,?_,?_,?_⟩
  · rw [cancel _ _ _ dn, Nat.add_assoc (_+_) _ _,
        ← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold L U
    rw [split_sign,split_sign,adjacent _ _ _ _ (by omega),eq]
    exact le_peak _ _ _ _
  · rw [cancel _ _ _ (by omega),← Nat.mul_add]
    apply Nat.mul_le_mul_left
    exact le_of_eq (attained.symm.trans (moved move t))
  · apply scale_sign
    have a := sign (t-h) true
    rw [← split_sign w (s d) σ (t-h)] at a
    exact a
  · rw [Nat.add_comm (2^n*U true) (2^n*U false)]
    apply scale_sign
    have a := sign t false
    rw [← split_sign w (s d) σ t, Nat.add_comm (load (side w σ true) _ _ _)] at a
    exact a

def batch (w start : I → ℕ) (p z : ℕ) :=
  ∑ i, if stamp (start i) p = z then w i else 0

theorem stamp_cover {p : ℕ} (hp : 0 < p) (w s start : I → ℕ)
    (shift : ∀ i, s i ≤ start i ∧ start i < s i + p) (z : ℕ) :
    batch w start p z ≤ 2 * peak w s p := by
  let t : ℤ := z+1-(p:ℤ)
  have a : batch w start p z ≤ load w s (t-p) p + load w s t p := by
    rw [adjacent _ _ _ _ (by omega)]
    apply sum_le_sum
    intro i _
    by_cases eq : stamp (start i) p = z
    · have q := stamp_window (start i) p hp
      have b := shift i
      rw [if_pos eq,if_pos (by unfold t; omega)]
    · rw [if_neg eq]
      exact Nat.zero_le _
  rw [two_mul]
  exact a.trans (Nat.add_le_add (le_peak _ _ _ _) (le_peak _ _ _ _))

/-- The recurrence need only be checked through the signed sums
    in real windows. Maximality and the last two-window cover are
    consequences, including when n = 0 or p = 1. -/
theorem batch_cost {w start : I → ℕ} {p n R : ℕ} (hp : 0 < p)
    (s : ℕ → I → ℕ) (σ : ℕ → I → Bool)
    (capacity : ∑ i, w i ≤ 2^n*R)
    (move : ∀ d, 0 < d → d ≤ n → ∀ i,
      s (d-1) i = s d i + if σ d i then width p (d-1) else 0)
    (sign : ∀ d, 0 < d → d ≤ n → Signed w (s d) (σ d) p d R)
    (shift : ∀ i, s 0 i ≤ start i ∧ start i < s 0 i + p)
    (z : ℕ) : batch w start p z ≤ (8*(G+1))*R := by
  let b := normalized w s p n
  have base : b n ≤ 2^n*R := by
    simp only [b,normalized,Nat.sub_self,pow_zero,one_mul]
    obtain ⟨t,h⟩ := peak_attained w (s n) (width p n)
    exact h.ge.trans ((load_le _ _ t _).trans capacity)
  have all : ∀ d, 0 < d → d ≤ n → WindowStep b (2^n*R) d :=
    fun d hd le => step hd le (move d hd le) (sign d hd le)
  have cover : 2^n * batch w start p z ≤ b 0 + b 0 := by
    simp only [b,normalized,width,pow_zero,one_mul,Nat.sub_zero]
    rw [← mul_add,← two_mul]
    exact Nat.mul_le_mul_left _ (stamp_cover hp _ _ _ shift z)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm (2^n) (8*(G+1))]
  exact batch_bound base all le_rfl le_rfl cover

end
end FlowShop.Windows
