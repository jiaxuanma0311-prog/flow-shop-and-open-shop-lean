import SearchWorkLinkPlans
import JointTagInvoice
import CheckWorkLink
import JointTagReady

namespace SharpFlow.Advice.Eliminate.Wiring.Invoice
open Sampling.Flexible Sampling.Flexible.Tagged CheckWork
set_option maxHeartbeats 500000
set_option maxRecDepth 3400

abbrev Generator := ℕ → Net Port × ℕ
variable (emit : Generator)

def circuit (n : ℕ) := (emit n).1
def ticks (n : ℕ) := (emit n).2

def row (q : ℕ) : ℕ × ℕ :=
  let r := Prime.Search.select (Prime.bits q)
  (r.1-2,8*(q+2)+r.2)

def length (d : Dim) (i : ℕ) := (d.val i,d.work i)

/-- Both kinds of query invoke exactly the same generator. Charge
    one list of tagged pins and, for each output record including
    the return, one pass matching the pair of source names. -/
def install (tag : Bool) (q a b prior : ℕ) : Net Port × ℕ :=
  let n := span q a b
  let raw := emit n
  let ps := ports tag q a b
  (Runner.fixedInput raw.1 ps, prior + (ps.length+2) + raw.2 +
    (ps.length+2)*Work.walk raw.1)

def checker (i : ℕ) :=
  let a := length dX i
  let b := length dY i
  install emit true i a.1 b.1 (a.2+b.2)

def decision (q : ℕ) :=
  let r := row q
  let a := length dX r.1
  install emit false q 0 (q+a.1) (r.2+a.2)

def feed : Work.Link.Feed where
  row := row
  slots q := (Prime.slots q,8*(q+2))
  fits := fun m q h => (format.runner (circuit emit)).fits m q h
  width := length dX
  cert := length dY
  verifier := checker emit
  decision := decision emit

def computed : Format := ⟨dX.val,dY.val⟩
theorem computed_eq : computed = format :=
  congrArg₂ Format.mk (funext dimX) (funext dimY)

theorem feed_eq : (feed emit).runner = format.runner (circuit emit) := by
  rw [←computed_eq]
  rfl

variable (write : ∀ n, (emit n).1.size+1 ≤ (emit n).2)
include write

theorem install_le (tag : Bool) (q a b prior : ℕ) :
    (install emit tag q a b prior).2 ≤ prep (ticks emit) prior (span q a b) := by
  rw [install]
  dsimp only
  rw [Tagged.count,Work.walk_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((write _).trans (Nat.le_succ _))) _

theorem feeds_le (i : ℕ) :
    (feed emit).charges.all i ≤ (prices format (ticks emit)).all i := by
  rw [←computed_eq]
  have test := install_le emit write true i (dX.val i) (dY.val i) (dX.work i+dY.work i)
  have solve := install_le emit write false i 0 (i+dX.val (Prime.Search.rowIndex i))
    (rowCost i+dX.work (Prime.Search.rowIndex i))
  exact Nat.add_le_add (Nat.add_le_add_left test _) solve

omit write in
theorem reserve_mono {a b : Work.Rates} (le : ∀ i, a.all i ≤ b.all i) (z : ℕ) :
    Work.reserve a z ≤ Work.reserve b z := by
  have sums : ∀ xs : List ℕ, (xs.map a.all).sum ≤ (xs.map b.all).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (le x) ih
  exact sums (List.range (z+1))

theorem reserve_le (z : ℕ) :
    Work.reserve (feed emit).charges z ≤ Work.reserve (prices format (ticks emit)) z :=
  reserve_mono (feeds_le emit write) z

end SharpFlow.Advice.Eliminate.Wiring.Invoice
