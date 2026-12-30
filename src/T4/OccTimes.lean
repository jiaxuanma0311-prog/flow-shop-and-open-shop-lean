import T4.Occ

/-! Explicit starts in Figure 1, the reflected schedule, and both
versions of the readout paths. -/
namespace FinalT4.Occ

def a0 (z : Bool) := if z then 0 else 3
def b0 (z : Bool) := if z then 3 else 0
def a1 (z : Bool) := if z then 3 else 0
def b1 (z : Bool) := if z then 0 else 3
def a2 (z : Bool) := if z then 0 else 3
def b2 (z : Bool) := if z then 3 else 0

def t01 (z : Bool) := if z then 1 else 4
def t12 (z : Bool) := if z then 3 else 1
def u0 (z : Bool) := if z then 3 else 2
def u2 (z : Bool) := if z then 5 else 0
def v0 (z : Bool) := if z then 0 else 5
def v2 (z : Bool) := if z then 2 else 3
def w0 (z : Bool) := if z then 2 else 3
def w2 (z : Bool) := if z then 0 else 5

def c (z : Bool) := if z then 4 else 0
def d (z : Bool) := if z then 0 else 2
def e (eight z : Bool) := if eight then 6 else c z

def bit (p q r : Bool) (i : Fin 3) : Bool :=
  if i = 0 then p else if i = 1 then q else r

def read (eight p q r : Bool) (i : Fin 3) : Nat :=
  let times : Nat × Nat × Nat :=
    if eight then (0,2,4) else
      match p,q,r with
      | true, true, false => (0,2,4)
      | true, false, true => (0,4,2)
      | false, true, true => (4,0,2)
      | false, false, true => (4,2,0)
      | false, true, false => (4,0,2)
      | true, false, false => (0,4,2)
      | _, _, _ => (0,2,4)
  if i = 0 then times.1 else if i = 1 then times.2.1 else times.2.2

theorem bit_eq (f : Fin 3 → Bool) (i : Fin 3) : bit (f 0) (f 1) (f 2) i = f i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl

theorem read_ok {eight p q r : Bool} (h : eight = true ∨ ¬(p = q ∧ q = r))
    (i : Fin 3) :
    read eight p q r i + 2 ≤ (if eight then 8 else 6) ∧
    Apart (e eight (bit p q r i)) 2 (read eight p q r i) 2 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    cases eight <;> cases p <;> cases q <;> cases r <;>
    simp [read, bit, e, c, Apart] at h ⊢

theorem clause_ok (eight p q r : Bool) :
    let f := read eight p q r
    Apart (f 0) 2 (f 1) 2 ∧ Apart (f 0) 2 (f 2) 2 ∧ Apart (f 1) 2 (f 2) 2 := by
  cases eight <;> cases p <;> cases q <;> cases r <;> simp [read, Apart]

theorem read_sep {eight p q r : Bool} (_h : eight = true ∨ ¬(p = q ∧ q = r))
    (i j : Fin 3) (hne : i ≠ j) :
    Apart (read eight p q r i) 2 (read eight p q r j) 2 := by
  obtain ⟨xy,xz,yz⟩ := clause_ok eight p q r
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | assumption | exact xy.symm | exact xz.symm | exact yz.symm

theorem path_ok (eight z : Bool) :
    c z + 2 ≤ 6 ∧ d z + 4 ≤ 6 ∧ e eight z + 2 ≤ (if eight then 8 else 6) ∧
    Apart (c z) 2 (d z) 4 ∧ Apart (d z) 4 (e eight z) 2 := by
  cases eight <;> cases z <;> simp [c,d,e,Apart]


/- At u, v and w exactly the two extreme free slots from Lemma 8
are used. Their middle slots remain compatible with the extension. -/
def Extreme (z : Bool) (s t : Nat) : Prop :=
  let x := if z then 3 else 0
  (s = x ∧ t = x+2) ∨ (t = x ∧ s = x+2)

theorem supply_ok (z : Bool) :
    Extreme z (u0 z) (u2 z) ∧ Extreme (!z) (v0 z) (v2 z) ∧ Extreme (!z) (w0 z) (w2 z) := by
  cases z <;> simp [Extreme,u0,u2,v0,v2,w0,w2]

/- Every internal node is checked with all its incident operations.
At a₀ we include the first edge of the readout path. -/
theorem figure_ok (z : Bool) :
    a0 z + 3 ≤ 6 ∧ b0 z + 3 ≤ 6 ∧ a1 z + 3 ≤ 6 ∧ b1 z + 3 ≤ 6 ∧
    a2 z + 3 ≤ 6 ∧ b2 z + 3 ≤ 6 ∧ t01 z + 1 ≤ 6 ∧ t12 z + 2 ≤ 6 ∧
    u0 z + 1 ≤ 6 ∧ u2 z + 1 ≤ 6 ∧ v0 z + 1 ≤ 6 ∧ v2 z + 1 ≤ 6 ∧
    w0 z + 1 ≤ 6 ∧ w2 z + 1 ≤ 6 ∧
    Apart (a0 z) 3 (b0 z) 3 ∧ Apart (a1 z) 3 (b1 z) 3 ∧ Apart (a2 z) 3 (b2 z) 3 ∧
    Apart (a0 z) 3 (u0 z) 1 ∧ Apart (a0 z) 3 (c z) 2 ∧ Apart (u0 z) 1 (c z) 2 ∧
    Apart (b0 z) 3 (t01 z) 1 ∧ Apart (b0 z) 3 (v0 z) 1 ∧ Apart (b0 z) 3 (w0 z) 1 ∧
    Apart (t01 z) 1 (v0 z) 1 ∧ Apart (t01 z) 1 (w0 z) 1 ∧ Apart (v0 z) 1 (w0 z) 1 ∧
    Apart (a1 z) 3 (t01 z) 1 ∧ Apart (b1 z) 3 (t12 z) 2 ∧
    Apart (a2 z) 3 (u2 z) 1 ∧ Apart (a2 z) 3 (t12 z) 2 ∧ Apart (u2 z) 1 (t12 z) 2 ∧
    Apart (b2 z) 3 (v2 z) 1 ∧ Apart (b2 z) 3 (w2 z) 1 ∧ Apart (v2 z) 1 (w2 z) 1 := by
  cases z <;> simp [a0,b0,a1,b1,a2,b2,t01,t12,u0,u2,v0,v2,w0,w2,c,Apart]

end FinalT4.Occ

