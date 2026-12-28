import GapGameFormula

namespace FlowShop.Game.Projection
open Classical Finset
noncomputable section
namespace Formula
variable {V : Type} [Fintype V] (f : Formula V) {u b P h z N : ℕ}

theorem size_bound : Fintype.card f.Index ≤ Fintype.card V + f.size := by
  simp only [Index,Fintype.card_sum,Fintype.card_coe]
  exact Nat.add_le_add_left f.term_size _

variable [Nonempty V]

def input_size (positive : 1 ≤ b)
    (length : Fintype.card V + f.size ≤ u) :
    (Bundle.base f.check).BooleanSize u b where
  I := f.Index
  J := Unit
  net := f.present
  tape := by
    have a : u ≤ u^(32*b) := Nat.le_self_pow (by omega) _
    exact (f.size_bound.trans length).trans (a.trans (Nat.le_self_pow (by decide) _))
  index := by
    rw [Fintype.card_unit]
    have v : 0 < Fintype.card V := Fintype.card_pos
    exact Nat.one_le_pow _ _ (by omega)

def input_verifier (P : ℕ) [Fact P.Prime] (positive : 1 ≤ b)
    (length : Fintype.card V + f.size ≤ u) : (Bundle.base f.check).Verifier P u b :=
  (f.input_size positive length).verifier P

/-- This interface contains no finite-field data. -/
def gates (b : ℕ) (M : Bundle) (t : ℕ) := Nonempty (M.BooleanSize t b)

/-- The additional invariant may restrict the class of circuits handled by
    the decoder. A size bound on the transcript alone need not suffice. -/
def readyAt (b N : ℕ) (extra : Bundle → ℕ → Prop) (M : Bundle) (t : ℕ) :=
  gates b M t ∧ ((M = Bundle.base f.check ∧ N ≤ t) ∨ extra M t)

variable [Fact P.Prime]

/-- The first circuit is the syntax tree of the input. Only local Boolean
    presentations are propagated by the supplied per-round constructor. -/
theorem tests (hb : 10 ≤ b) (ex : 25 + 8*b ≤ 6*h)
    (hz : 1024*b ≤ z) (large : 8^z ≤ P) (hp : P ≤ N)
    (len : Fintype.card V + f.size ≤ N)
    {extra : Bundle → ℕ → Prop}
    (make : Bundle.LocalConstruction (f.readyAt b N extra) b h)
    (ds : ∀ M : Bundle, M.game.RepetitionAt z) :
    ∃ (w : ℕ) (M : Bundle) (B : M.Verifier P (2*w) b),
      ((2*w)^(32*b))^16 ≤ P ∧ Fintype.card (Fin (4*z) → M.E) ≤ N^((1+8*h)*(4*z)) ∧
      (((∃ x, ∀ l, ¬ M.game.valid x l) ∧ ¬ Sat f.check) ∨
      ∃ p : M.game.Ports ((2*w)^(32*b)),
        (Sat f.check → LocalWires.Coherent (M.game.parallel (4*z)) (ZMod P)
          none (B.wires.circuit ((2*w)^(32*b))) (B.wires.index p)) ∧
        (¬ Sat f.check → LocalWires.PassBound P (M.game.parallel (4*z))
          none (B.wires.circuit ((2*w)^(32*b))) (B.wires.index p))) := by
  apply Bundle.sat_to_tests f.check hb ex hz large hp (by omega) _ make _ ds
  · intro t ht
    exact ⟨⟨f.input_size (by omega) (len.trans ht)⟩,Or.inl ⟨rfl,ht⟩⟩
  · intro M t ready _
    exact ⟨ready.1.some.verifier P⟩

#print axioms input_verifier
#print axioms tests
end Formula

end
end FlowShop.Game.Projection
