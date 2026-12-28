import GapGameWorkBuildData
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
variable {M : Bundle} {T a n A C k : ℕ} {s : State M T a}
  [DecidableEq M.X] (b : Data s) (D : Decoder (length T a) T A C k (M.S × Bool))

/-- The physical word table is determined by the decoder numbering. -/
structure Key (D : Deck n A) (num : D.S ≃ Fin (Fintype.card D.S)) where
  words : D.S ↪ Raw.Binary n A
  canonical : words = Raw.encoding D num

theorem Key.good {D : Deck n A} {num : D.S ≃ Fin (Fintype.card D.S)} (w : Key D num) :
    ∃ z, Raw.Codes w.words z := by
  rw [w.canonical]
  exact (Raw.rank D num)

def adapt {l d : ℕ} {S J K U : Type} {input output : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (K → Bool)} {g : (J → U) → Option S} (h : input = output)
    (B : Raw.Gate l output code g) : Raw.Gate l input code g := h.symm ▸ B

def retarget {l d : ℕ} {S J K U : Type} {input : U ↪ (Fin (d+1) → Bool)}
    {code target : S ↪ (K → Bool)} {g : (J → U) → Option S} (h : target = code)
    (B : Raw.Gate l input code g) : Raw.Gate l input target g := h.symm ▸ B

namespace Data
variable (ht : 16 ≤ T) (ha : 225 ≤ a)

def run (x : M.X) :=
  letI : Nonempty (s.P.Position x) := ⟨anchor s x,s.P.net.o⟩
  let e := b.description ht ha x
  let h := (Work.description.mp (show Nonempty (Description (length T a) (input s x) b.ordinal)
    from ⟨e⟩)).arity
  D.run (s.P.Position x) (input s x) h e

theorem fee (x : M.X) : (b.run D ht ha x).2 ≤ C*(length T a+1)^k := by
  letI : Nonempty (s.P.Position x) := ⟨anchor s x,s.P.net.o⟩
  unfold run
  exact D.charge _ _ _ _

def dispatch :=
  let rows := s.order.X.items.map fun x => (⟨x,b.run D ht ha x⟩ :
    Σ y, (Σ V : Local D.D T (input s y),
      ∀ i ρ, Raw.Gate D.l (Raw.encoding D.D D.number) (Raw.coded (M.S × Bool) b.ordinal)
        (V.dec i ρ)) × ℕ)
  (rows.toArray,(rows.map (fun x => x.2.2)).sum)

theorem read (x : M.X) :
    s.order.X.read (b.dispatch D ht ha).1 x = some ⟨x,b.run D ht ha x⟩ :=
  s.order.X.reads (fun y => (⟨y,b.run D ht ha y⟩ :
    Σ z, (Σ V : Local D.D T (input s z),
      ∀ i ρ, Raw.Gate D.l (Raw.encoding D.D D.number) (Raw.coded (M.S × Bool) b.ordinal)
        (V.dec i ρ)) × ℕ)) x

theorem price :
    (b.dispatch D ht ha).2 = (s.order.X.items.map (fun x => (b.run D ht ha x).2)).sum := by
  simp only [dispatch,List.map_map,Function.comp_def]

noncomputable def pack : Pack s.P D.D (anchor s) := fun x =>
  Batch.withDomain (b.run D ht ha x).1.1

variable [DecidableEq M.S] [DecidableEq s.P.J] (key : Key D.D D.number)

def chip (x : M.X) (i : s.P.Position x) (ρ : D.D.R) :
    Chip (Batch.guardedLength s.P D) key.words s.P.augmented
      ((b.run D ht ha x).1.1.dec i ρ) :=
  letI := D.eqJ
  let V := (Index.fin (Fintype.card D.D.S)).via D.number.symm
  let B := retarget b.coding (adapt key.canonical ((b.run D ht ha x).1.2 i ρ))
  let W := convert (b.letters.prod Index.bool) s.J.opt s.P.augmented B
  protect D.query V W key.good

#print axioms chip
end Data
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
