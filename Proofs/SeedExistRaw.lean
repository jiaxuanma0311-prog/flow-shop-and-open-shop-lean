import SeedExistGrowth
import JointBlock

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

/-- The same gate as in the clock compiler, annotated with its enabled
    flag, budget and the child's unadjusted list. -/
structure Cell (A C U : Type) (T : ℕ) where
  gate : Gate A C U T
  active : C → Bool
  budget : ℝ
  output : U → List ℕ

variable (g : ℕ → Cell A C U T)
def probe (V : Type) (i : ℕ) : Program (A × V) (C × Bool) where
  step n c a := ((g n).gate.next c.1 a.1, if i = n then (g n).active c.1 else c.2)
  accept c := c.2

def piece (n : ℕ) (c : C) := if (g n).active c then (g n).budget else 0

def raw (port : U → V → U) (row : ℕ → A × V) (u : U) : ℕ → C → List ℕ
  | 0, _ => []
  | n+1, c =>
    (if (g n).active c then (g n).output (port u (row n).2) else []) ++
    raw port row u n ((g n).gate.next c (row n).1)

variable (V : Type) [Fintype A] [Fintype V] [Nonempty A] [Nonempty V]

def expected : ℕ → C → ℝ
  | 0, _ => 0
  | n+1, c => piece g n c + mean (fun a => expected n ((g n).gate.next c a))

theorem fixed {n i : ℕ} (h : n ≤ i) (c : C) (f : Bool) :
    fresh (probe g V i) n (c,f) = if f then 1 else 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [fresh]
    simp only [probe,if_neg (show i ≠ n by omega)]
    exact (congrArg mean (funext (fun a : A × V => ih (by omega)
      ((g n).gate.next c a.1)))).trans (mean_const _)

theorem expected_eq (n : ℕ) (c : C) :
    ∑ i ∈ range n, fresh (probe g V i) n (c,false) * (g i).budget =
      expected g n c := by
  induction n generalizing c with
  | zero => simp [expected]
  | succ n ih =>
    rw [sum_range_succ,expected,add_comm]
    congr 1
    · rw [fresh]
      have k (a : A × V) : fresh (probe g V n) n ((probe g V n).step n (c,false) a) =
          if (g n).active c then 1 else 0 := by
        simp only [probe,if_true]
        exact fixed g V le_rfl _ _
      simp_rw [k,mean_const]
      simp [piece,ite_mul]
    · have k (i : ℕ) (hi : i ∈ range n) :
          fresh (probe g V i) (n+1) (c,false) * (g i).budget =
          mean (fun a => fresh (probe g V i) n ((g n).gate.next c a,false) * (g i).budget) := by
        rw [fresh,mean_product]
        have ne : i ≠ n := (mem_range.mp hi).ne
        simp only [probe,if_neg ne,mean_const]
        simp only [mean,←sum_mul,div_mul_eq_mul_div]
      rw [sum_congr rfl k]
      simp_rw [←ih]
      simp only [mean,div_eq_mul_inv,←sum_mul]
      rw [sum_comm]
      simp only [sum_mul]

omit [Fintype A] [Fintype V] [Nonempty A] [Nonempty V] in
theorem row_fixed {n i : ℕ} (h : n ≤ i) (c : C) (f : Bool) (r : ℕ → A × V) :
    onRow (probe g V i) r n (c,f) = if f then 1 else 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [onRow]
    simp only [probe,if_neg (show i ≠ n by omega)]
    exact ih (by omega) _

omit [Fintype A] [Fintype V] [Nonempty A] [Nonempty V] in
theorem raw_eq (port : U → V → U) (r : ℕ → A × V) (u : U) (n : ℕ) (c : C) :
    ((raw g port r u n c).length:ℝ) =
      ∑ i ∈ range n, onRow (probe g V i) r n (c,false) *
        ((g i).output (port u (r i).2)).length := by
  induction n generalizing c with
  | zero => simp [raw]
  | succ n ih =>
    rw [raw,List.length_append,Nat.cast_add,ih,sum_range_succ,add_comm]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [onRow]
      simp only [probe,if_neg (mem_range.mp hi).ne]
    · rw [onRow]
      have eq : (probe g V n).step n (c,false) (r n) =
          ((g n).gate.next c (r n).1,(g n).active c) := by simp [probe]
      rw [eq,row_fixed g V le_rfl]
      split <;> simp

#print axioms raw_eq

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
