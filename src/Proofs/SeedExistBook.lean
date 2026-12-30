import SeedExistRaw

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

abbrev Book (A C U : Type) (T : ℕ) := List (Cell A C U T)

def annotate : Book A C U T → ℕ → Cell A C U T
  | [], _ => ⟨idle,fun _ => false,0,fun _ => []⟩
  | x::xs, n => if n = xs.length then x else annotate xs n

theorem gate_eq (xs : Book A C U T) (n : ℕ) :
    (annotate xs n).gate = gateAt (xs.map Cell.gate) n := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [annotate,List.map_cons,gateAt,List.length_map]
    split <;> simp [ih]

variable [Fintype A]

def budget : Book A C U T → C → ℝ
  | [], _ => 0
  | x::xs, c => (if x.active c then x.budget else 0) +
    mean (fun a => budget xs (x.gate.next c a))

theorem restriction (g h : ℕ → Cell A C U T) (n : ℕ)
    (agree : ∀ i < n, g i = h i) (c : C) :
    expected g n c = expected h n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [expected,expected,piece,piece,agree n (by omega)]
    simp only [ih (fun i a => agree i (by omega))]

theorem compute (xs : Book A C U T) (c : C) :
    expected (annotate xs) xs.length c = budget xs c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have eq : annotate (x::xs) xs.length = x := by simp [annotate]
    have agree (i) (h : i < xs.length) : annotate (x::xs) i = annotate xs i := by
      rw [annotate,if_neg h.ne]
    rw [List.length_cons,expected,budget,piece,eq]
    simp only [restriction _ _ _ agree,ih]

variable [Nonempty A] [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
    [Fintype U] [Fintype C]

theorem block_length (xs : Book A C U T) (c : C) (port : U → V → U)
    (perm : ∀ v, Function.Bijective (fun u => port u v)) (table : R → ℕ → A × V)
    {δ S : ℝ} {d m : ℕ} (dn : 0 ≤ δ) (size : Fintype.card C * 2 ≤ m)
    (g : good table xs.length m δ)
    (h : budget xs c ≤ S)
    (bound : ∀ i < xs.length, 0 ≤ (annotate xs i).budget ∧ (annotate xs i).budget ≤ S)
    (induction : ∀ i < xs.length,
      mean (fun u => ((annotate xs i).output u).length) ≤
        (annotate xs i).budget * (1+xs.length*δ)^d) :
    mean (fun r => mean (fun u => ((raw (annotate xs) port (table r) u xs.length c).length:ℝ))) ≤
      S * (1+xs.length*δ)^(d+1) := by
  have mass := expected_eq (annotate xs) V xs.length c
  rw [compute] at mass
  simp_rw [raw_eq,←Fin.sum_univ_eq_sum_range]
  refine length_step_program dn table g (fun i => probe (annotate xs) V i.val)
    (fun _ => (c,false)) (by simpa using size) (fun i => (annotate xs i.val).budget)
    (fun i u => ((annotate xs i.val).output u).length) (fun r i u => port u (table r i.val).2)
    (fun _ _ => perm _) (fun i => bound i.val i.isLt) ?_ (fun i => induction i.val i.isLt)
  rw [←Fin.sum_univ_eq_sum_range] at mass
  exact mass.le.trans h

#print axioms block_length

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
