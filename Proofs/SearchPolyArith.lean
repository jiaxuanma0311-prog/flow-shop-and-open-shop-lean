import SearchPolyArithScan
import SearchPolyBase

namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
open Prime.Search Wiring
set_option maxHeartbeats 500000

universe u
variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}
variable {q : X → ℕ}

private theorem fixedPower (h : Can M c (fun x => W.nat (q x))) (e : ℕ) :
    Can M c (fun x => W.nat (q x ^ e)) := by
  induction e with
  | zero => simpa only [pow_zero] using Can.const M c (.nat 1)
  | succ e ih => simpa only [pow_succ] using ih.mul h

/-- The dimension expressions are fixed at program construction time. -/
theorem Can.dimVal (h : Can M c (fun x => W.nat (q x))) (d : CheckWork.Dim) :
    Can M c (fun x => W.nat (d.val (q x))) := by
  induction d with
  | lit n => exact Can.const M c (.nat n)
  | param => exact h.add (Can.const M c (.nat 2))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pred _ a => exact a.sub (Can.const M c (.nat 1))
  | cover _ a => exact a.cover
  | power _ k a => exact fixedPower a k

theorem Can.dimWork (h : Can M c (fun x => W.nat (q x))) (d : CheckWork.Dim) :
    Can M c (fun x => W.nat (d.work (q x))) := by
  have k (n : ℕ) := Can.const M c (.nat n)
  induction d with
  | lit n => exact k (n+1)
  | param => exact h.add (k 3)
  | add a b s t => exact (((s.add t).add (h.dimVal a)).add (h.dimVal b)).add (k 2)
  | mul a b s t => exact ((s.add t).add ((h.dimVal a).mul (h.dimVal b))).add (k 2)
  | pred _ a => exact a.add (k 2)
  | cover a s => exact (s.add ((k 4).mul ((h.dimVal a).add (k 1)))).add (k 2)
  | power a n s => exact ((s.add (k n)).add (fixedPower (h.dimVal a) n)).add (k 2)

theorem Bound.dimVal (b : Bound M c q) (d : CheckWork.Dim) :
    Bound M c (fun x => d.val (q x)) := b.small d.small

theorem Bound.dimWork (b : Bound M c q) (d : CheckWork.Dim) :
    Bound M c (fun x => d.work (q x)) := b.small d.work_small

theorem Can.primeBits (h : Can M c (fun x => W.nat (q x))) :
    Can M c (fun x => W.nat (Prime.bits (q x))) :=
  ((h.sub (Can.const M c (.nat 1))).log2).add (Can.const M c (.nat 1))

theorem Can.slots (h : Can M c (fun x => W.nat (q x))) :
    Can M c (fun x => W.nat (Prime.slots (q x))) :=
  (Can.const M c (.nat 2)).mul h.primeBits

theorem Bound.slots (b : Bound M c q) : Bound M c (fun x => Prime.slots (q x)) := by
  apply ((Bound.const M c 2).mul (b.add (Bound.const M c 1))).mono
  intro x
  unfold Prime.slots Prime.bits
  have := Nat.log2_le_self (q x-1)
  omega

theorem Bound.row (b : Bound M c q) : Bound M c (fun x => (Invoice.row (q x)).1) := by
  apply b.slots.mono
  intro x
  exact (Nat.sub_le _ _).trans (select_spec (Prime.bits (q x)) (by unfold Prime.bits; omega)).2.2.1

theorem Bound.rowCost (b : Bound M c q) : Bound M c (fun x => (Invoice.row (q x)).2) := by
  apply (((Bound.const M c 8).mul (b.add (Bound.const M c 2))).add
    ((Bound.const M c 40).mul ((b.add (Bound.const M c 2)).pow 2))).mono
  intro x
  apply Nat.add_le_add_left
  apply (Prime.Search.query (q x)).2.2.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold Prime.bits
  have := Nat.log2_le_self (q x-1)
  omega

private theorem zeroTest (h : Can M c (fun x => W.nat (q x))) :
    Can M c (fun x => W.bit (decide (q x = 0))) := by
  apply (h.eq (Can.const M c (.nat 0))).congr
  intro x
  simp

private theorem doTest (h : Can M c (fun x => W.nat (q x))) (b : Bound M c q) :
    Can M c (fun x => W.bit (test (q x)).1) := by
  let r := fun x => List.range (q x-2)
  have two := Can.const M c (.nat 2)
  have rows := (h.sub two).range (b.mono (fun x => Nat.sub_le _ 2))
  have divs : Can M c (fun x => codeList W.nat (badDiv (q x) (q x-2))) := by
    apply rows.keep (fun x i => decide (q x % (i+2) = 0))
    exact zeroTest ((h.lift r W.nat).mod ((Can.item M c r W.nat).add (two.lift r W.nat)))
  apply ((two.le h).both (zeroTest divs.len)).congr
  intro x
  rw [test, sieve_failed]

private theorem doScan {lo : X → ℕ} (l : Can M c (fun x => W.nat (lo x)))
    (h : Can M c (fun x => W.nat (q x))) (b : Bound M c q) :
    Can M c (fun x => W.nat (scan (lo x) (q x)).1) := by
  let r := fun x => List.range (q x)
  have a := Can.item M c r W.nat
  have t := doTest a ((b.lift r W.nat).mono fun i => (List.mem_range.mp i.mem).le)
  have rows : Can M c (fun x => codeList W.nat (candidates (lo x) (q x))) :=
    (h.range b).keep (fun x i => decide (lo x ≤ i) && (test i).1)
      (((l.lift r W.nat).le a).both t)
  have z := Can.const M c (.nat 0)
  apply (rows.key z z).congr
  intro x
  rw [first_candidate]

private theorem doScanCost (lo : X → ℕ) (h : Can M c (fun x => W.nat (q x)))
    (b : Bound M c q) : Can M c (fun x => W.nat (scan (lo x) (q x)).2) := by
  let r := fun x => List.range (q x)
  have k (n : ℕ) := (Can.const M c (.nat n)).lift r W.nat
  have fees := (h.range b).map W.nat (fun _ i => 6*(i-2)+1+3+9)
    (((((k 6).mul ((Can.item M c r W.nat).sub (k 2))).add (k 1)).add (k 3)).add (k 9))
  apply ((Can.const M c (.nat 1)).add fees.sum).congr
  intro x
  rw [scan_cost (lo x)]

theorem Can.row (h : Can M c (fun x => W.nat (q x))) (b : Bound M c q) :
    Can M c (fun x => W.nat (Invoice.row (q x)).1) :=
  (doScan h.primeBits (h.slots.add (Can.const M c (.nat 1)))
    (b.slots.add (Bound.const M c 1))).sub (Can.const M c (.nat 2))

theorem Can.rowCost (h : Can M c (fun x => W.nat (q x))) (b : Bound M c q) :
    Can M c (fun x => W.nat (Invoice.row (q x)).2) :=
  ((Can.const M c (.nat 8)).mul (h.add (Can.const M c (.nat 2)))).add
    (doScanCost (fun x => Prime.bits (q x)) (h.slots.add (Can.const M c (.nat 1)))
      (b.slots.add (Bound.const M c 1)))

end SharpFlow.Advice.Eliminate.SearchPoly
