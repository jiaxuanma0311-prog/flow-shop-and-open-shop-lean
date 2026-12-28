import GapGameWorkDecoder
import GapGameWorkFee

namespace FlowShop.Game.Projection.Bundle.Apply.Work
open Classical
set_option maxHeartbeats 500000
set_option exponentiation.threshold 4200
variable {M : Bundle} {T a A C k n : ℕ} {p : Parameters}

variable [DecidableEq M.X]
/-- The input order for each description is supplied by the edge and
    tape dictionaries. The NAND list is the actual data passed to FHY. -/
structure Batch (P : Tight M T a) where
  o : Order M
  I : Index P.I
  cover : Covered M
  code : ∀ x, Description (length T a) (P.checks x)

namespace Batch
variable {P : Tight M T a} (b : Batch P)

theorem exists_at (P : Tight M T a) (ht : 16 ≤ T) (ha : 225 ≤ a)
    (o : Order M) (I : Index P.I) (cov : Covered M) : Nonempty (Batch P) := by
  have hw := (Raw.standard_width (M.S × Bool)).trans (P.alphabet (by omega))
  have h (x : M.X) : Nonempty (Description (length T a) (P.checks x)) :=
    description.mpr (by
      have q := P.description x ht ha (Raw.standard (M.S × Bool)) (by rw [Fintype.card_fin];exact hw)
      convert q using 1)
  exact ⟨o,I,cov,fun x => (h x).some⟩

variable (D : Decoder (length T a) T A C k (M.S × Bool))

noncomputable def call (x : M.X) :=
  letI : Nonempty (P.Position x) := ⟨(b.cover x).some,P.net.o⟩
  let h := (description.mp (show Nonempty (Description (length T a) (P.checks x)) from
    ⟨b.code x⟩)).arity
  D.run (P.Position x) (P.checks x) h (b.code x)

theorem fee (x : M.X) : (b.call D x).2 ≤ C*(length T a+1)^k := by
  letI : Nonempty (P.Position x) := ⟨(b.cover x).some,P.net.o⟩
  unfold call
  exact D.charge _ _ _ _

def withDomain {X S : Type} {D : Deck n A} {i j : Fintype X} {f : (X → S) → Prop}
    (v : @Local n A D T X S i f) : @Local n A D T X S j f where
  ask := @Local.ask n A D T X S i f v
  dec := @Local.dec n A D T X S i f v
  perfect := @Local.perfect n A D T X S i f v
  robust := by
    have e : j = i := Subsingleton.elim _ _
    subst j
    exact @Local.robust n A D T X S i f v

noncomputable def checks : Checks P D.D := fun x => withDomain (b.call D x).1.1

/-- Emit every local query request by walking the old left vertices
    once. The dependent payload contains all its gates and its seed table. -/
abbrev Payload (P : Tight M T a) (D : Decoder (length T a) T A C k (M.S × Bool)) :=
  Σ y, Σ V : Local D.D T (P.checks y),
    ∀ i ρ, Raw.Gate D.l (Raw.encoding D.D D.number) (Raw.standard (M.S × Bool))
      (V.dec i ρ)

noncomputable def materialize :=
  let rows : List (Payload P D × ℕ) := b.o.X.items.map fun x =>
    let out := b.call D x
    (⟨x,out.1⟩, out.2)
  ((rows.map Prod.fst).toArray,(rows.map Prod.snd).sum)

theorem entry (x : M.X) :
    b.o.X.read (b.materialize D).1 x = some ⟨x,(b.call D x).1⟩ := by
  have t := b.o.X.reads (fun y => (⟨y,(b.call D y).1⟩ : Payload P D)) x
  simpa only [materialize,List.map_map,Function.comp_def,Index.load] using t

theorem price :
    (b.materialize D).2 = (b.o.X.items.map (fun x => (b.call D x).2)).sum := by
  simp only [materialize,List.map_map,Function.comp_def]

end Batch

def atScale {u : ℕ} (ext : Provider p) (ok : p.Fits a) (large : minimum p a ≤ u)
    (P : Tight M (u^8) a) :
    Decoder (length (u^8) a) (u^8) p.A ext.constant ext.exponent (M.S × Bool) :=
  let h := available large
  let d := domain ok h.2.1 h.2.2 P
  ext.make _ _ d.1 d.2.1 d.2.2.1 h.2.1
    (le_trans (by have := h.2.1;omega : 2 ≤ u^8) (Nat.le_self_pow (by have := ok.1;omega) _))
    ((step_size large).trans (Nat.pow_le_pow_right (by have := h.1;omega) (by decide)))
    _ d.2.2.2.1 (P.alphabet (by have := h.2.1;omega))
    (Nat.pow_le_pow_right (by have := h.2.1;omega) (by have := ok.1;omega))

end FlowShop.Game.Projection.Bundle.Apply.Work
