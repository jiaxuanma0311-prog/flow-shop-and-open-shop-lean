import T4.Matrix

/-! Enumeration is input to this phase. The two scans charge four word operations per
cons (advance, deconstruct, combine or write, return) plus one for nil. A cell
uses a budget of 20 more for tag dispatch, bounded arithmetic, comparison and
return. Query costs are charged on every invocation, including recomputation
of complete row and column loads. -/
namespace FinalT4

variable {A B D : Type}

def dense [Catalog D] (P : D → D → Nat) : List (List Nat) :=
  Catalog.ls.map fun x => Catalog.ls.map (P x)

namespace Writer

def visit (f : A → B × Nat) : List A → List B × Nat
  | [] => ([],1)
  | x :: xs =>
    let a := f x
    let b := visit f xs
    (a.1 :: b.1, a.2 + b.2 + 4)

def scan (f : A → Nat × Nat) : List A → Nat × Nat
  | [] => (0,1)
  | x :: xs =>
    let a := f x
    let b := scan f xs
    (a.1 + b.1, a.2 + b.2 + 4)

theorem visit_value (f : A → B × Nat) (xs : List A) :
    (visit f xs).1 = xs.map (fun a => (f a).1) := by
  induction xs <;> simp_all [visit]

theorem scan_value (f : A → Nat × Nat) (xs : List A) :
    (scan f xs).1 = (xs.map fun a => (f a).1).sum := by
  induction xs <;> simp_all [scan]

theorem visit_cost (f : A → B × Nat) (xs : List A) {K : Nat} (h : ∀ x, (f x).2 ≤ K) :
    (visit f xs).2 ≤ xs.length * (K + 4) + 1 := by
  induction xs with
  | nil => simp [visit]
  | cons x xs ih =>
    simp only [visit,List.length_cons,Nat.succ_mul]
    have := h x
    omega

theorem scan_cost (f : A → Nat × Nat) (xs : List A) {K : Nat} (h : ∀ x, (f x).2 ≤ K) :
    (scan f xs).2 ≤ xs.length * (K + 4) + 1 := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [scan,List.length_cons,Nat.succ_mul]
    have := h x
    omega

theorem scan_load [Catalog A] [DecidableEq A] [Fintype A]
    (p : A → Nat) (f : A → Nat × Nat) (h : ∀ a, (f a).1 = p a) :
    (scan f Catalog.ls).1 = load p := by
  rw [scan_value]
  simp only [h, ← List.sum_toFinset p Catalog.nodup,load]
  rw [show (Catalog.ls (A:=A)).toFinset = Finset.univ by ext; simp [Catalog.mem]]

variable [Catalog A] [Catalog B] [DecidableEq A] [DecidableEq B]

def cell (query : A → B → Nat × Nat) : PadIndex A B → PadIndex A B → Nat × Nat
  | (.inl m,i), (.inl n,k) =>
    let s := scan (query m) Catalog.ls
    (if m = n ∧ shift i k < 6 - s.1 then 1 else 0, s.2 + 20)
  | (.inr j,i), (.inr l,k) =>
    let s := scan (fun m => query m j) Catalog.ls
    (if j = l ∧ shift i k < 6 - s.1 then 1 else 0, s.2 + 20)
  | (.inl m,i), (.inr j,k) =>
    let q := query m j
    (if i = k then q.1 else 0, q.2 + 20)
  | (.inr j,i), (.inl m,k) =>
    let q := query m j
    (if i = k then q.1 else 0, q.2 + 20)

variable [Fintype A] [Fintype B]
theorem cell_correct (P : A → B → Nat) (query : A → B → Nat × Nat)
    (hq : ∀ m j, (query m j).1 = P m j) :
    ∀ x y, (cell query x y).1 = pad P x y := by
  rintro ⟨m|j,i⟩ ⟨n|l,k⟩ <;> simp only [cell,pad,hq]
  · rw [scan_load (P m) (query m) (hq m)]
  · rw [scan_load (fun m => P m j) (fun m => query m j) (fun m => hq m j)]

private theorem scan_bound {U : Type} [Catalog U] [Fintype U]
    (f : U → Nat × Nat) {K D : Nat} (h : ∀ u, (f u).2 ≤ K) (hd : Fintype.card U ≤ D) :
    (scan f Catalog.ls).2 + 20 ≤ (D+1) * (K + 32) := by
  have hs := scan_cost f Catalog.ls h
  rw [catalog_length U] at hs
  have he := Nat.mul_le_mul hd (show K+4 ≤ K+32 by omega)
  rw [Nat.succ_mul]
  omega

theorem cell_cost (query : A → B → Nat × Nat) {K : Nat}
    (hq : ∀ m j, (query m j).2 ≤ K) :
    ∀ x y, (cell query x y).2 ≤ (Fintype.card (PadIndex A B) + 1) * (K + 32) := by
  rintro ⟨m|j,i⟩ ⟨n|l,k⟩ <;> simp only [cell]
  · exact scan_bound (query m) (hq m) (by rw [pad_card]; omega)
  · have := hq m l
    rw [Nat.succ_mul]
    omega
  · have := hq n j
    rw [Nat.succ_mul]
    omega
  · exact scan_bound (fun m => query m j) (fun m => hq m j) (by rw [pad_card]; omega)

theorem loop_cost {U W : Type} [Catalog U] [Fintype U] (f : U → W × Nat)
    {K : Nat} (h : ∀ u, (f u).2 ≤ K) :
    (visit f Catalog.ls).2 ≤ (Fintype.card U + 1) * (K + 4) := by
  have hv := visit_cost f Catalog.ls h
  rw [catalog_length U] at hv
  rw [Nat.succ_mul]
  omega

end Writer

open Writer
variable [Catalog A] [Catalog B] [Catalog (PadIndex A B)] [DecidableEq A] [DecidableEq B]

def emitPad (query : A → B → Nat × Nat) : List (List Nat) × Nat :=
  visit (fun x => visit (cell query x) Catalog.ls) Catalog.ls

variable [Fintype A] [Fintype B]

theorem emitPad_correct (P : A → B → Nat) (query : A → B → Nat × Nat)
    (hq : ∀ m j, (query m j).1 = P m j) :
    (emitPad query).1 = dense (pad P) := by
  simp only [emitPad,visit_value,cell_correct P query hq,dense]

theorem emitPad_cost (query : A → B → Nat × Nat) {K : Nat}
    (hq : ∀ m j, (query m j).2 ≤ K) :
    (emitPad query).2 ≤ (Fintype.card (PadIndex A B) + 1)^3 * (K + 64) := by
  let d := Fintype.card (PadIndex A B) + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  have add (k : Nat) : d * k + 4 ≤ d * (k + 4) := by
    rw [Nat.mul_add]
    omega
  have hrow (x : PadIndex A B) :
      (visit (cell query x) Catalog.ls).2 ≤ d * (d * (K + 36)) := by
    exact le_trans (loop_cost _ (cell_cost query hq x)) (Nat.mul_le_mul_left d (add (K + 32)))
  apply le_trans (loop_cost _ hrow)
  change d * (d * (d * (K + 36)) + 4) ≤ d^3 * (K + 64)
  rw [show d^3 * (K + 64) = d * (d * (d * (K + 64))) by simp [pow_succ,Nat.mul_assoc]]
  apply Nat.mul_le_mul_left
  apply le_trans (add (d * (K + 36)))
  apply Nat.mul_le_mul_left
  apply le_trans (add (K + 36))
  exact Nat.mul_le_mul_left _ (by omega)

end FinalT4
