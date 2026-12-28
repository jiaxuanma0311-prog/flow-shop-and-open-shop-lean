import GapGameWorkBuildTransfer
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option exponentiation.threshold 4200
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5000
variable {n T A C k : ℕ} {S : Type} [Fintype S] [Nonempty S]

/-- A physical return from a single FHY constructor. Only the original
    gate table is required. Both code tables are constructed locally. -/
structure Physical (D : Decoder n T A C k S) where
  gates : ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop)
    (h : Fintype.card X ≤ n) {ordinal : S ≃ Fin (Fintype.card S)}
    (d : Description n f ordinal) i ρ,
    Mask ((D.run X f h d).1.2 i ρ).net

def Physical.key {D : Decoder n T A C k S} (_p : Physical D) : Key D.D D.number :=
  ⟨Raw.encoding D.D D.number,rfl⟩

variable {M : Bundle} {a : ℕ} {p : Parameters}

/-- The domain and the size tests below agree with Work.Provider.
    Only a single instance of the literature construction is invoked. -/
structure Tables (D : Provider p) where
  emit : ∀ (n T : ℕ) (start : p.first ≤ n) (low : (n:ℝ)^(-p.α) ≤ 1/(T:ℝ))
    (half : 1/(T:ℝ) ≤ 1/2) (ht : 16 ≤ T) (hn : 2 ≤ n) (bits : degree n p.A + 4 ≤ T)
    (S : Type) [Fintype S] [Nonempty S] (small : (Fintype.card S:ℝ) ≤ (n:ℝ)^p.γ)
    (short : Fintype.card S ≤ T^10) (enough : T^4096 ≤ n),
    Physical (D.make n T start low half ht hn bits S small short enough)

def Tables.scale {u : ℕ} {ext : Provider p} (Q : Tables ext) (ok : p.Fits a) (large : minimum p a ≤ u)
    (P : Tight M (u^8) a) :
    Physical (atScale ext ok large P) :=
  let h := available large
  let d := domain ok h.2.1 h.2.2 P
  Q.emit (length (u^8) a) (u^8) d.1 d.2.1 d.2.2.1 h.2.1
    (le_trans (by have := h.2.1;omega : 2 ≤ u^8) (Nat.le_self_pow (by have := ok.1;omega) _))
    ((step_size large).trans (Nat.pow_le_pow_right (by have := h.1;omega) (by decide)))
    (M.S × Bool) d.2.2.2.1 (P.alphabet (by have := h.2.1;omega))
    (Nat.pow_le_pow_right (by have := h.2.1;omega) (by have := ok.1;omega))


/-- Each layer includes the accessors needed to produce the actual
    gates at the next scale. No gate list is stored as a hypothesis. -/
structure Source (M : Bundle) (T a : ℕ) where
  state : State M T a
  letters : Index M.S
  masks : ∀ x, Mask (state.P.net.net x)
  eqE : DecidableEq M.E
  eqX : DecidableEq M.X
  eqY : DecidableEq M.Y
  eqS : DecidableEq M.S
  eqI : DecidableEq state.P.I
  eqJ : DecidableEq state.P.J

open SharpFlow.Advice
noncomputable def start (F : Eliminate.Formula) (x v : Bits) (k : ℕ) (top a : ℕ)
    (ht : 2 ≤ top) (ha : 225 ≤ a) (len : (F.input x v k).length ≤ top) :
    Source (base (Eliminate.predicate F x v k)) top a :=
  ⟨initial F x v k top a ht ha len,Index.bool,fun _ => Mask.initial F x v k,
    inferInstanceAs (DecidableEq (Fin (k+1))),inferInstanceAs (DecidableEq Unit),
    inferInstanceAs (DecidableEq (Fin (k+1))),inferInstanceAs (DecidableEq Bool),
    inferInstanceAs (DecidableEq (Eliminate.QueryGates.Index F k)),
    inferInstanceAs (DecidableEq Unit)⟩

def Source.prepare (s : Source M T a)
    {D : Decoder (length T a) T A C k (M.S × Bool)} (_p : Physical D) : Data s.state :=
  letI := s.eqI
  Mask.data s.masks s.letters s.eqS

def provide {s : State M T a} [DecidableEq M.X] (b : Data s)
    {D : Decoder (length T a) T A C k (M.S × Bool)} (p : Physical D)
    (ht : 16 ≤ T) (ha : 225 ≤ a) (x : M.X) i ρ :
    Mask ((b.run D ht ha x).1.2 i ρ).net :=
  letI : Nonempty (s.P.Position x) := ⟨Data.anchor s x,s.P.net.o⟩
  let d := b.description ht ha x
  let h := (Work.description.mp (show Nonempty (Description (length T a) (Data.input s x) b.ordinal)
    from ⟨d⟩)).arity
  p.gates (s.P.Position x) (Data.input s x) h d i ρ

#print axioms provide
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
