import T4.Pad
import Mathlib.Algebra.BigOperators.Fin

namespace FinalT4
namespace Padding

theorem shift_count (i : Fin 3) (d : Nat) (hd : d ≤ 3) :
    (∑ k, if shift i k < d then 1 else 0 : Nat) = d ∧
    (∑ k, if shift k i < d then 1 else 0 : Nat) = d := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  simp only [Fin.sum_univ_three]
  rcases hi with rfl | rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl <;> decide

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]

theorem diag_sum (g : Nat → Nat) (h0 : g 0 = 0) (h1 : g 1 = 1)
    (a : A) (f : A → Nat) (r : Fin 3 → Nat)
    (hr : (∑ k, if r k < f a then 1 else 0 : Nat) = f a) :
    (∑ x, ∑ k, g (if a = x ∧ r k < f x then 1 else 0)) = f a := by
  rw [Finset.sum_eq_single a]
  · simp [hr,h0,h1,apply_ite g]
  · intro x _ hx
    simp [Ne.symm hx,h0]
  · simp

theorem off_sum (g : Nat → Nat) (h0 : g 0 = 0) (i : Fin 3) (p : B → Nat) :
    (∑ y, ∑ k : Fin 3, g (if i = k then p y else 0)) = ∑ y, g (p y) := by
  simp [apply_ite g, h0]

theorem axis_shape (p : B → Nat) (h : Good p) (q : C → Nat)
    (hs : ∀ g : Nat → Nat, g 0 = 0 → g 1 = 1 →
      (∑ z, g (q z)) = (6 - load p) + ∑ y, g (p y)) :
    load q = 6 ∧ deg q ≤ 4 := by
  have ha : load q = (6 - load p) + load p := hs id rfl rfl
  have hb : deg q = (6 - load p) + deg p := by
    simpa only [deg,Finset.sum_boole,Nat.cast_id] using hs (fun t => if 0 < t then 1 else 0) rfl rfl
  unfold Good at h
  omega

end Padding

open Padding
variable {M J : Type} [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J]

theorem pad_balanced {P : M → J → Nat} (h : Valid P) : Balanced (pad P) := by
  constructor
  · rintro ⟨m|j,i⟩ ⟨n|l,k⟩ <;> simp only [pad] <;> split <;> first | exact h.bound _ _ | decide
  · rintro ⟨m|j,i⟩
    · apply axis_shape (P m) (h.row m)
      intro g h0 h1
      rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
      simp only [pad]
      rw [off_sum g h0 i (P m)]
      exact congrArg (· + ∑ j, g (P m j)) (diag_sum g h0 h1 m (fun _ => 6 - load (P m))
        (shift i) (shift_count i _ (Nat.sub_le_iff_le_add.mpr (by have := (h.row m).1; omega))).1)
    · apply axis_shape _ (h.col j)
      intro g h0 h1
      rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Nat.add_comm]
      simp only [pad]
      rw [off_sum g h0 i (fun m => P m j)]
      have hl := (h.col j).1
      exact congrArg (· + ∑ m, g (P m j)) (diag_sum g h0 h1 j (fun _ => 6 - load (fun m => P m j))
        (shift i) (shift_count i _ (by dsimp only; omega)).1)
  · rintro ⟨m|j,i⟩
    · apply axis_shape _ (h.row m)
      intro g h0 h1
      rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
      simp only [pad, @eq_comm _ _ m, @eq_comm _ _ i]
      rw [off_sum g h0 i (P m)]
      have hl := (h.row m).1
      exact congrArg (· + ∑ j, g (P m j)) (diag_sum g h0 h1 m (fun n => 6 - load (P n))
        (fun k => shift k i) (shift_count i _ (by dsimp only; omega)).2)
    · apply axis_shape _ (h.col j)
      intro g h0 h1
      rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Nat.add_comm]
      simp only [pad, @eq_comm _ _ j, @eq_comm _ _ i]
      rw [off_sum g h0 i (fun m => P m j)]
      have hl := (h.col j).1
      exact congrArg (· + ∑ m, g (P m j)) (diag_sum g h0 h1 j (fun l => 6 - load (fun m => P m l))
        (fun k => shift k i) (shift_count i _ (by dsimp only; omega)).2)

end FinalT4

