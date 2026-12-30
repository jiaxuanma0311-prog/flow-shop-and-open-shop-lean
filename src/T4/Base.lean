import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace FinalT4

def Apart (a p b q : Nat) : Prop := a+p ≤ b ∨ b+q ≤ a
theorem Apart.symm {a p b q : Nat} (h : Apart a p b q) : Apart b q a p := Or.symm h

def early (t : Nat) : Bool := decide (t ≤ 1)
def Leaf (a : Nat) : Prop := a ≤ 1 ∨ (3 ≤ a ∧ a ≤ 4)
def Star (a b : Nat) : Prop := a+3 ≤ 7 ∧ b+3 ≤ 7 ∧ Apart a 3 b 3
def Link (p a b t : Nat) : Prop := t+p ≤ 7 ∧ Apart t p a 3 ∧ Apart t p b 3

variable {M J : Type}

structure Schedule (P : M → J → Nat) (T : Nat) (s : M → J → Nat) : Prop where
  fin : ∀ m j, 0 < P m j → s m j + P m j ≤ T
  row : ∀ m j k, j ≠ k → 0 < P m j → 0 < P m k → Apart (s m j) (P m j) (s m k) (P m k)
  col : ∀ j m n, m ≠ n → 0 < P m j → 0 < P n j → Apart (s m j) (P m j) (s n j) (P n j)

def Feasible (P : M → J → Nat) (T : Nat) := ∃ s, Schedule P T s

def load {A : Type} [Fintype A] (p : A → Nat) := ∑ a, p a
def deg {A : Type} [Fintype A] (p : A → Nat) :=
  (Finset.univ.filter (fun a => 0 < p a)).card

def Good {A : Type} [Fintype A] (p : A → Nat) :=
  3 ≤ load p ∧ load p ≤ 6 ∧ deg p + 2 ≤ load p

structure Valid [Fintype M] [Fintype J] (P : M → J → Nat) : Prop where
  bound : ∀ m j, P m j ≤ 4
  row : ∀ m, Good (P m)
  col : ∀ j, Good (fun m => P m j)

structure Balanced [Fintype M] [Fintype J] (P : M → J → Nat) : Prop where
  bound : ∀ m j, P m j ≤ 4
  row : ∀ m, load (P m) = 6 ∧ deg (P m) ≤ 4
  col : ∀ j, load (fun m => P m j) = 6 ∧ deg (fun m => P m j) ≤ 4

end FinalT4
