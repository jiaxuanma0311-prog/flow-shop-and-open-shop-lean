import GapGameWorkBuildStep
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1500

/-- Computational access to the five finite gate relations.
    The distinguished output and the read pins are already data. -/
structure Mask {I : Type} (N : Net I) where
  band : ∀ i j k, Decidable (N.band i j k)
  bnot : ∀ i j, Decidable (N.bnot i j)
  copy : ∀ i j, Decidable (N.copy i j)
  one : ∀ i, Decidable (N.one i)
  zero : ∀ i, Decidable (N.zero i)

namespace Mask
variable {I X : Type} {N : Net I}

def rename (f : I ≃ X) (m : Mask N) : Mask (Raw.rename f N) :=
  ⟨fun i j k => m.band (f.symm i) (f.symm j) (f.symm k),
   fun i j => m.bnot (f.symm i) (f.symm j),
   fun i j => m.copy (f.symm i) (f.symm j),
   fun i => m.one (f.symm i),fun i => m.zero (f.symm i)⟩

open SharpFlow.Advice SharpFlow.Advice.Eliminate
def initial (F : Eliminate.Formula) (x v : Bits) (k : ℕ) :
    Mask (QueryGates.net F x v k) := by
  constructor <;> intros <;> simp only [QueryGates.net] <;> infer_instance

variable {M : Bundle} {T a : ℕ} {s : State M T a}

def active [DecidableEq s.P.I] (x : M.X) (m : Mask (s.P.net.net x)) :
    ∀ t, Decidable (s.P.toCompact.entry x t)
  | .inl (i,j,k) => m.band i j k
  | .inr (.inl (i,j)) => m.bnot i j
  | .inr (.inr (.inl (i,j))) => m.copy i j
  | .inr (.inr (.inr (.inl i))) =>
    letI := m.one i
    inferInstanceAs (Decidable ((s.P.net.net x).one i ∨ i = s.P.net.o))
  | .inr (.inr (.inr (.inr (.inl i)))) => m.zero i
  | .inr (.inr (.inr (.inr (.inr (e,j,i))))) =>
    inferInstanceAs (Decidable (s.P.net.wires e j = i))

def data [DecidableEq s.P.I] (m : ∀ x, Mask (s.P.net.net x))
    (letters : Index M.S) (eqS : DecidableEq M.S) : Data s where
  letters := letters
  eqS := eqS
  flags x t := @decide _ (active (s:=s) x (m x) t)
  stored x t := @decide_eq_true_iff _ (active (s:=s) x (m x) t)

open Raw
variable {l c d : ℕ} {J S K U : Type}
    {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {bits : S ↪ (K → Bool)} {g : (J → U) → Option S}

def recode [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (bits : S ↪ (K → Bool)) (B : Gate l input code g)
    (m : Mask B.net) : Mask (Recode.net bits B) := by
  letI := m.band
  letI := m.bnot
  letI := m.copy
  letI := m.one
  letI := m.zero
  constructor <;> intros <;> simp only [Recode.net] <;> infer_instance

def guard [Fintype J] [DecidableEq J] (B : Gate l input bits g)
    (bound : Fin (d+1) → Bool) (m : Mask B.net) : Mask (Raw.guard B bound) := by
  letI := m.band
  letI := m.bnot
  letI := m.copy
  letI := m.one
  letI := m.zero
  constructor <;> intros <;> simp only [Raw.guard] <;> infer_instance

def extend [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {more : S ↪ (Option K → Bool)} (B : Chip l input more g)
    (m : Mask B.net) : Mask B.extend := by
  letI := m.band
  letI := m.bnot
  letI := m.copy
  letI := m.one
  letI := m.zero
  constructor <;> intros <;> simp only [Chip.extend] <;> infer_instance

end Mask
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
