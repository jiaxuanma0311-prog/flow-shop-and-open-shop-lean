import GapGameWorkBatch
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Batch
open Classical
variable {M : Bundle} {T a A C k : ℕ} {P : Tight M T a}
    [DecidableEq M.X] (b : Batch P) (D : Decoder (length T a) T A C k (M.S × Bool))

abbrev Record (P : Tight M T a) (D : Decoder (length T a) T A C k (M.S × Bool))
    (x : M.X) :=
  Σ V : Local D.D T (P.checks x),
    ∀ i ρ, Raw.Gate D.l (Raw.encoding D.D D.number) (Raw.standard (M.S × Bool))
      (V.dec i ρ)

def fetch (table : Array (Payload P D)) (x : M.X) : Option (Record P D x) :=
  match b.o.X.read table x with
  | none => none
  | some ⟨y,v⟩ => if h : y = x then some (h ▸ v) else none

theorem found (x : M.X) : b.fetch D (b.materialize D).1 x = some (b.call D x).1 := by
  simp [fetch,b.entry D]

abbrev Occurrence (M : Bundle) {T a A C k : ℕ} (P : Tight M T a)
    (D : Decoder (length T a) T A C k (M.S × Bool)) :=
  D.D.J × M.E × P.I × D.D.R

def requests := D.query.prod (b.o.E.prod (b.I.prod D.seed))

def inspect (table : Array (Payload P D)) (p : Occurrence M P D) :=
  let x := M.game.left p.2.1
  (b.fetch D table x).map fun v =>
    (x,v.1.ask (⟨p.2.1,rfl⟩,p.2.2.1) p.2.2.2 p.1)

noncomputable def cache :=
  let t := b.materialize D
  (t.1,(b.requests D).load (b.inspect D t.1),t.2)

theorem query [DecidableEq M.E] [DecidableEq P.I]
    [DecidableEq D.D.J] [DecidableEq D.D.R] (p : Occurrence M P D) :
    (b.requests D).read (b.cache D).2.1 p =
      some (some ((b.checks D).access p.2.1 p.2.2 p.1)) := by
  simp only [cache,Index.reads,inspect,b.found D,Option.map_some]
  rfl

end FlowShop.Game.Projection.Bundle.Apply.Work.Batch
