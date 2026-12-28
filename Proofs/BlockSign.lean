import BlockTiming
import BlockNorm

/-! A column is one block of one path. Row labels may depend on
    machine and position and are fixed before applying the signing
    theorem. Unused row labels are allowed. -/
namespace FlowShop.Multiscale
open Finset FlowShop.Windows
noncomputable section

variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y] [DecidableEq Y]

structure Paths (J X : Type) where
  n : J → ℕ
  e : J → ℕ → ℕ
  w : X → J → ℕ → ℕ
  R : ℕ
  H : ℕ
  pos : 0 < R

namespace Paths

variable (p : Paths J X)

abbrev Op := Σ j, Fin (p.n j)
abbrev Col (L : ℕ) := Σ j, Fin (columns (p.e j) L (p.n j))
abbrev Signs := J → Flags

def c (j : J) (x : X) (i : ℕ) := (p.w x j i:ℚ) / p.R
def expn (o : p.Op) := p.e o.1 o.2.val
def clk (f : Signs (J:=J)) (r : ℕ) (o : p.Op) :=
  start (p.e o.1) (f o.1) p.H r o.2.val

structure Valid (p : Paths J X) : Prop where
  load : ∀ j, duration (p.e j) (p.n j) ≤ 2^p.H
  sep : ∀ j, Separated (p.c j) (p.n j)
  norm : ∀ j i, i < p.n j → ∑ x, (p.c j x i)^2 ≤ 1
  cap : ∀ x, ∑ o : p.Op, 2^p.expn o * p.w x o.1 o.2.val ≤ 2^p.H*p.R

def group (L : ℕ) (o : p.Op) : p.Col L :=
  ⟨o.1,⟨block (p.e o.1) L o.2.val, Nat.lt_succ_of_le
    (block_mono _ _ o.2.isLt.le)⟩⟩

def extend (label : X → p.Op → Y) (default : Y) (j : J) (x : X) (i : ℕ) :=
  if hi : i < p.n j then label x ⟨j,⟨i,hi⟩⟩ else default

def matrix (L : ℕ) (label : X → p.Op → Y) (zero : Y) (r : Fin L × X × Y) (u : p.Col L) :=
  entry (p.e u.1) (p.n u.1) L u.2.val r.1.val (p.c u.1)
    (p.extend label zero u.1) r.2.1 r.2.2

theorem matrix_norm (h : p.Valid) (L : ℕ) (label : X → p.Op → Y) (zero : Y)
    (u : p.Col L) : ∑ r, p.matrix L label zero r u ^ 2 ≤ 1 :=
  column_norm (h.sep u.1) (h.norm u.1) _ _ _ _

def bit (b : Bool) : ℚ := if b then 1 else -1

def marked (L : ℕ) (label : X → p.Op → Y) (k : ℕ) (x : X) (a : Y) (o : p.Op) :=
  if p.expn o = k ∧ label x o = a then p.c o.1 x o.2.val * wt (L-k) else 0

omit [Fintype J] [Fintype X] [Fintype Y] in
theorem signed_path (L : ℕ) (label : X → p.Op → Y) (zero : Y)
    (z : p.Col L → Bool) (k : Fin L) (x : X) (a : Y) (j : J) :
    (∑ b : Fin (columns (p.e j) L (p.n j)),
      bit (z ⟨j,b⟩) * p.matrix L label zero (k,x,a) ⟨j,b⟩) =
    ∑ i : Fin (p.n j), bit (z (p.group L ⟨j,i⟩)) * p.marked L label k.val x a ⟨j,i⟩ := by
  simp only [matrix,entry,mul_sum]
  rw [sum_comm,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  let b : Fin (columns (p.e j) L (p.n j)) := (p.group L ⟨j,i⟩).2
  have eq : b.val = block (p.e j) L i.val := rfl
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp only [term,← eq,true_and,extend,dif_pos i.isLt,marked,expn]
    rfl
  · intro d _ ne
    have no : block (p.e j) L i.val ≠ d.val := fun e => ne (Fin.ext (e.symm.trans eq.symm))
    simp [term,no]

omit [Fintype X] [Fintype Y] in
theorem signed (L : ℕ) (label : X → p.Op → Y) (zero : Y)
    (z : p.Col L → Bool) (k : Fin L) (x : X) (a : Y) :
    (∑ u, bit (z u) * p.matrix L label zero (k,x,a) u) =
    ∑ o, bit (z (p.group L o)) * p.marked L label k.val x a o := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  exact sum_congr rfl fun j _ => p.signed_path L label zero z k x a j

end Paths

end
end FlowShop.Multiscale
