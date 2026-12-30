import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace FinalT1
open Finset

/-- The listed visits form an array in route order within each job.
    Interleaving different jobs is immaterial. No order on machines is imposed. -/
structure Shop where
  n : ℕ
  m : ℕ
  N : ℕ
  hn : 0 < n
  hm : 2 ≤ m
  job : Fin N → ℕ
  mac : Fin N → ℕ
  p : Fin N → ℕ
  hj : ∀ i, job i < n
  hi : ∀ i, mac i < m
  uniq : ∀ i k, job i = job k → mac i = mac k → i = k

namespace Shop
variable (s : Shop)
abbrev Op := {i : Fin s.N // 0 < s.p i}
def jobs (j : ℕ) : Finset s.Op := univ.filter fun i => s.job i.val = j
def machines (a : ℕ) : Finset s.Op := univ.filter fun i => s.mac i.val = a
def B : ℕ := max ((range s.n).sup (fun j => ∑ i ∈ s.jobs j, s.p i.val))
                 ((range s.m).sup (fun a => ∑ i ∈ s.machines a, s.p i.val))
def q := 1 + Nat.clog 2 s.m
theorem job_le (j : ℕ) : ∑ i ∈ s.jobs j, s.p i.val ≤ s.B := by
  by_cases h : j < s.n
  · exact (le_sup (f := fun j => ∑ i ∈ s.jobs j, s.p i.val) (mem_range.mpr h)).trans (le_max_left _ _)
  · have z : s.jobs j = ∅ := by
      ext i
      simp [jobs, ne_of_lt ((s.hj i.val).trans_le (le_of_not_gt h))]
    simp [z]
theorem mac_le (a : ℕ) : ∑ i ∈ s.machines a, s.p i.val ≤ s.B := by
  by_cases h : a < s.m
  · exact (le_sup (f := fun a => ∑ i ∈ s.machines a, s.p i.val) (mem_range.mpr h)).trans (le_max_right _ _)
  · have z : s.machines a = ∅ := by
      ext i
      simp [machines, ne_of_lt ((s.hi i.val).trans_le (le_of_not_gt h))]
    simp [z]
theorem N_le : s.N ≤ s.n*s.m := by
  let f (i : Fin s.N) : Fin s.n × Fin s.m := (⟨_,s.hj i⟩,⟨_,s.hi i⟩)
  have inj : Function.Injective f := fun i k h =>
    s.uniq i k (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2.val) h)
  simpa using Fintype.card_le_of_injective f inj
theorem ops_le : Fintype.card s.Op ≤ s.N := by
  simpa using (Fintype.card_le_of_injective (fun i : s.Op => i.val) Subtype.val_injective)
end Shop
end FinalT1
