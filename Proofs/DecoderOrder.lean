import DecoderOrderCode

namespace SharpFlow.Advice.Eliminate.GamePoly.Decode
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open UniformWork Work.Build Slots
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 6200

variable {L : Class} {m : Native L}

namespace Order

/-- Discard the dictionary, replacing it by the ordinary ordinal list
    and replacing every input occurrence by its position in that list. -/
def number (x : W) : W :=
  let t := x.snd.snd.snd.snd
  .pair x.fst (.pair x.snd.fst (.pair x.snd.snd.fst (.pair x.snd.snd.snd.fst
    (.pair (ids t.fst.list.length) (code t.fst t.snd)))))

theorem number_poly (m : Native L) : m.poly number := by
  have a := m.right m.identity
  have b := m.right a
  have c := m.right b
  have d := m.right c
  have ords := m.tabs (m.left d) 1 0
  simp only [one_mul,Nat.add_zero] at ords
  exact m.pair (m.left m.identity) (m.pair (m.left a) (m.pair (m.left b) (m.pair
    (m.left c) (m.pair ords (code_poly (m.left d) (m.right d))))))

theorem number_ask {X : Type} [Fintype X] (n T width : ℕ) (symbols : W)
    (I : Work.Index X) (loc : X → W) (gates : W) :
    number (ask n T width symbols (tab I loc) gates) =
      ask n T width symbols (ids (Fintype.card X)) (code (tab I loc) gates) := by
  change ask n T width symbols (ids (tab I loc).list.length) (code (tab I loc) gates) = _
  rw [tab_list,List.length_map,I.size]

end Order

variable {n T A C k : ℕ}
    {S : Type} [Fintype S] [Nonempty S]
    {D : Work.Decoder n T A C k S}

/-- The input has just the common size parameters, alphabet cardinality,
    arity, and a flat list of NAND tokens with zero-based input pins.
    Reading a pin uses a fixed out-of-range default. No graph, game,
    old identifiers, inverse index or arbitrary name dictionary is given. -/
def OrderedReturns (g : W → W) (view : Physical D) (Z : D.D.Z ↪ W) : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop)
    (ord : S ≃ Fin (Fintype.card S)) (dom : Fintype.card X ≤ n)
    (b : Work.Description n f ord) (code : W), Order.Plain code →
    code.list.foldr (Polish.run (Order.pin b.axis
      (Bundle.Apply.degree (Fintype.card S) 1+1))) [] = [b.net] →
    g (ask n T b.width (ids (Fintype.card S)) (ids (Fintype.card X)) code) =
      answer Z view dom b b.axis

theorem ordered_returns {g : W → W} {view : Physical D} {Z : D.D.Z ↪ W}
    (uniform : OrderedReturns g view Z) :
    Returns (fun s => g (Order.number s)) view Z := by
  intro X _ _ f ord dom b loc gates valid
  dsimp only
  rw [Order.number_ask]
  exact uniform X f ord dom b _ (Order.plain _ _) (Order.parsed valid)

variable {p : Parameters} {E : Work.Provider p} {Q : Tables E}

/-- External single-circuit constructor on ordinary numbered inputs. -/
structure Canonical (m : Native L) (Q : Tables E) where
  raw : W → W
  poly : m.poly raw
  uniform : ∀ (n T : ℕ) (start : p.first ≤ n) (low : (n:ℝ)^(-p.α) ≤ 1/(T:ℝ))
    (half : 1/(T:ℝ) ≤ 1/2) (ht : 16 ≤ T) (hn : 2 ≤ n) (bits : Bundle.Apply.degree n p.A+4 ≤ T)
    (S : Type) [Fintype S] [Nonempty S] (small : (Fintype.card S:ℝ) ≤ (n:ℝ)^p.γ)
    (short : Fintype.card S ≤ T^10) (enough : T^4096 ≤ n),
    ∃ Z, OrderedReturns raw (Q.emit n T start low half ht hn bits S small short enough) Z

def Canonical.routine (dec : Canonical m Q) : Routine m Q where
  raw s := dec.raw (Order.number s)
  poly := m.compose (Order.number_poly m) dec.poly
  uniform := by
    intro n T start low half ht hn bits S _ _ small short enough
    obtain ⟨Z,h⟩ := dec.uniform n T start low half ht hn bits S small short enough
    exact ⟨Z,ordered_returns h⟩

#print axioms Order.parsed
#print axioms Canonical.routine

end SharpFlow.Advice.Eliminate.GamePoly.Decode
