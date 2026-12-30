import T4.Base

namespace FinalT4

abbrev PadIndex (M J : Type) := (M ⊕ J) × Fin 3

def shift (i k : Fin 3) := (k.val + 3 - i.val) % 3

variable {M J : Type}

def Best (P : M → J → Nat) (t : Nat) := Feasible P t ∧ ∀ T, Feasible P T → t ≤ T

variable [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J]

def pad (P : M → J → Nat) : PadIndex M J → PadIndex M J → Nat
  | (.inl m, i), (.inl n, k) =>
    if m = n ∧ shift i k < 6 - load (P m) then 1 else 0
  | (.inr j, i), (.inr l, k) =>
    if j = l ∧ shift i k < 6 - load (fun m => P m j) then 1 else 0
  | (.inl m, i), (.inr j, k) => if i = k then P m j else 0
  | (.inr j, i), (.inl m, k) => if i = k then P m j else 0

theorem pad_card (M J : Type) [Fintype M] [Fintype J] :
    Fintype.card (PadIndex M J) = 3 * (Fintype.card M + Fintype.card J) := by
  simp [PadIndex, Nat.mul_comm]

end FinalT4
