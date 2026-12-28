import RouteGood

namespace SharpFlow.Tests
open Finset FlowShop FlowShop.Game
open scoped Classical
noncomputable section

variable {E X Y H S I J T Ω Z U : Type}
  {n t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J]
  [DecidableEq J] [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X]
  [Fintype Y] [Fintype S] [Nonempty S]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  (lines : ℕ → X → ℕ → (Slot B.o → ZMod (t+1)) → ℕ)
  (a : Choices n (t+1)) (all : a.fullSpectrum)
  (path : ∀ e, Ω → Fin (Window.lengthAt (t+1) e) → ℕ)

abbrev Start := Seed (ZMod (t+1)) (Slot B.o)
abbrev Base (y) := Incoming G y × Start G B
abbrev space (u : Seed (ZMod (t+1)) J) (e : E) :=
  W B.o (B.C (G.left e)) (B.idx e) u

variable [AddCommGroup T] (R : ∀ u e, T →+ space G B u e)

def code (y : Y) (u : Seed (ZMod (t+1)) J) (i : ℕ)
    (v : Base G B y) (k : ℕ) (tw : T × Ω) : ℕ × ℕ × Ω :=
  let z := v.2 + Slice.move (space G B u v.1.val) (R u v.1.val tw.1)
  (lines i (G.left v.1.val) k z.2,(-z.1).val,tw.2)

end
end SharpFlow.Tests

