import SeedExistStitch

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

/-- Erasing clock updates leaves the output program. Thus its generated
    positions need not know the slot set used to test readability. -/
def erase (x : Cell A C U T) : Cell A C U 0 :=
  ⟨⟨x.gate.next,fun _ _ _ t => t,fun _ _ _ => monotone_id,fun _ _ _ _ => le_rfl⟩,
    x.active,x.budget,x.output⟩

theorem erase_call (H H' : Finset (ℕ × ℕ)) (out : U → List ℕ) (d : ℕ) (s : ℝ) :
    (terminal (A:=A) (C:=C) (source H T out) s out d).map erase =
      (terminal (A:=A) (C:=C) (source H' T out) s out d).map erase := by
  simp only [terminal,List.map_cons]
  rfl

theorem erase_guard (on : Mode → Bool) (x : Cell A C U T) :
    erase (guarded on x) = guarded on (erase x) := by
  simp [erase,guarded,lift]

theorem erase_branch (coin : A → Mode) (xs ys : Book A C U T) :
    (branch coin xs ys).map erase = branch coin (xs.map erase) (ys.map erase) := by
  simp only [branch,List.map_cons,List.map_append,List.map_map,Function.comp_def,erase_guard]
  rfl

theorem erase_index (xs : Book A C U T) (n : ℕ) :
    annotate (xs.map erase) n = erase (annotate xs n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,annotate,List.length_map]
    split <;> simp [ih]

theorem erase_raw (xs : Book A C U T) (port : U → V → U) (row : ℕ → A × V)
    (u : U) (n : ℕ) (c : C) :
    raw (annotate (xs.map erase)) port row u n c = raw (annotate xs) port row u n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [raw,raw,erase_index,ih]
    rfl

#print axioms erase_raw

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
