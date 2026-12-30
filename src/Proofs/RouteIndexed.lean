import RouteDense
import RouteEmit

namespace SharpFlow

/-- Inputs to the numerical part of the reduction. The caller supplies
    indexed access to the walk data, equation rows and padded paths.
    No projection, tested coordinate, or machine order is input. -/
structure Indexed (A K : Type) where
  width : ℕ
  window : ℕ
  layout : Elimination.Layout (Option A)
  left : ℕ → ℕ → ℕ
  base : ℕ → ℕ → Option A → K
  rows : ℕ → ℕ → List (Option A → K)
  probe : ℕ → ℕ → ℕ → Option A → K
  tag : (A → K) → ℕ
  val : K → ℕ
  stream : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

namespace Indexed
variable {A K : Type} [Field K] [DecidableEq K] (d : Indexed A K)

/-- Keep one copy of the materialized scalar signals and of the path
    accessor for each ordinary letter. -/
structure Signals where
  shift : ℕ
  power : ℕ
  position : ℕ → ℕ
  charge : ℕ

def signal (j i k : ℕ) : Signals :=
  let z := d.layout.applyRows (d.rows j i) (d.probe j i k)
  let y := d.base j i + z.1
  let e := d.val (-(y none))
  ⟨d.tag (fun a => y (some a)), e, d.stream j i k e, z.2⟩

/-- The fallback on an out-of-range index serves only to extend a
    finite table to the total functions of the mathematical model. -/
@[noinline] def tabulate {T : Type} (n : ℕ) (f : ℕ → T) : ℕ → T :=
  let data := ((List.range n).map f).toArray
  fun i => match data[i]? with
    | some x => x
    | none => f i

theorem tabulate_eq {T : Type} (n : ℕ) (f : ℕ → T) : tabulate n f = f := by
  funext i
  by_cases h : i < n
  · simp [tabulate,List.getElem?_eq_getElem,h]
  · simp [tabulate,List.getElem?_eq_none,not_lt.mp h]

def stored (n P : ℕ) : ℕ → ℕ → ℕ → Signals :=
  tabulate n (fun j => tabulate P (fun i => tabulate P (d.signal j i)))

theorem stored_eq (n P : ℕ) : d.stored n P = d.signal := by
  simp only [stored,tabulate_eq]

structure Valid (n P : ℕ) : Prop where
  hp : 0 < P
  hn : 2 ≤ n
  side : ∀ j i, d.left j i < d.width
  shift : ∀ j i k, (d.signal j i k).shift < d.width
  power : ∀ j i k, (d.signal j i k).power < P
  point : ∀ j i k r, (d.signal j i k).position r < d.window
  sorted : ∀ j i k r s, r < s → s < 4^(P-(d.signal j i k).power) →
    (d.signal j i k).position r < (d.signal j i k).position s

variable {n P : ℕ}
def prepare (h : d.Valid n P) : Choices n P :=
  let table := d.stored n P
  { hp := h.hp
    hn := h.hn
    B := d.width
    J := d.window
    left := d.left
    shift := fun j i k => (table j i k).shift
    exp := fun j i k => (table j i k).power
    path := fun j i k => (table j i k).position
    left_lt := h.side
    shift_lt := by simpa only [table,stored_eq] using h.shift
    exp_lt := by simpa only [table,stored_eq] using h.power
    path_lt := by simpa only [table,stored_eq] using h.point
    increasing := by simpa only [table,stored_eq] using h.sorted }

def matrix (h : d.Valid n P) := (d.prepare h).emit

end Indexed
end SharpFlow
