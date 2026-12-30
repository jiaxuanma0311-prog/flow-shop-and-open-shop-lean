import GapGameSize

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {V : Type} [Fintype V] [Fintype E]

/-- A composable invariant. The edge bound is written with a telescoping
    factor so its exponent is independent of the number of rounds. -/
structure Bounded (φ : (V → Bool) → Bool) (G : Projection E X Y L S)
    (top u b h : ℕ) : Prop where
  positive : 1 ≤ u
  large : 10 ≤ b
  built : Built φ G u
  sizes : G.LocalSizes u b
  edges : Fintype.card E * u^h ≤ Fintype.card V * top^h

variable {G} {φ : (V → Bool) → Bool} {top u b h d : ℕ}

theorem Bounded.start (φ : (V → Bool) → Bool)
    (ht : 1 ≤ top) (hb : 10 ≤ b) (hv : Fintype.card V ≤ top) :
    Bounded φ (initial φ) top top b h := by
  refine ⟨ht,hb,.start top,⟨?_,?_⟩,le_rfl⟩
  · intro x
    refine le_trans (le_trans card_irrel.le (Fintype.card_subtype_le (fun e => (initial φ).left e = x))) (hv.trans ?_)
    exact Nat.le_self_pow (by omega) top
  · intro y
    refine le_trans (Fintype.card_le_one_iff.mpr ?_) (Nat.one_le_pow _ _ ht)
    rintro ⟨e,he⟩ ⟨f,hf⟩
    exact Subtype.ext (he.trans hf.symm)

variable {R A Z Dg : Type} [Nonempty E] [Fintype X]
    [Fintype R] [Nonempty R] [Fintype J] [Nonempty J] [Fintype A] [Nonempty A]
    [Fintype Z] [Fintype Dg] [Nonempty Dg] [Field K] [Fintype K]
    {D : G.Decoder R J A Z}
    {step : ∀ y, D.compose.Incoming y → Dg → D.compose.Incoming y}
    {code : A → Polynomial K}

theorem Bounded.advance (old : Bounded φ G top (u^8) b h)
    (r : G.Round u D step code d)
    (port : ∀ y r, Function.Injective (fun e => step y e r))
    (queries : Fintype.card J ≤ (u^8)^b)
    (degree : Fintype.card Dg ≤ u^24)
    (factor : Fintype.card Dg * Fintype.card K ≤ u^25)
    (seeds : Fintype.card R ≤ u^h) (exp : 25 + 8*b ≤ 6*h) :
    Bounded φ (D.compose.reduced step code) top u b h := by
  refine ⟨r.positive,old.large,.grow old.built r,
    G.next_sizes D step code old.sizes port r.positive old.large queries degree factor,?_⟩
  refine le_trans ?_ old.edges
  rw [edge_count,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_assoc (Fintype.card R * Fintype.card J),mul_comm (Fintype.card K)]
  refine le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul seeds queries) factor)) ?_
  rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right r.positive (by omega)

omit [Nonempty E] [Fintype X] in
theorem Bounded.le_polynomial {N : ℕ} (c : Bounded φ G top u b h)
    (maxScale : top ≤ N^8) (vars : Fintype.card V ≤ N) :
    Fintype.card E ≤ N^(1+8*h) := by
  have a := Nat.le_mul_of_pos_right (Fintype.card E) (pow_pos c.positive h)
  rw [pow_add,pow_one,pow_mul]
  exact (a.trans c.edges).trans (Nat.mul_le_mul vars (Nat.pow_le_pow_left maxScale _))

variable [Fintype Y] [Fintype S] [Nonempty S] {P z w : ℕ} [Fact P.Prime]

omit [Nonempty J] [Fintype J] in
theorem Bounded.to_tests (c : Bounded φ G top (2*w) b h)
    (B : G.LocalWires (ZMod P) I J)
    (hw : P ≤ w ^ z) (ds : G.RepetitionAt z) :
    ((∃ x, ∀ l, ¬ G.valid x l) ∧ ¬ Sat φ) ∨
    ∃ p : G.Ports ((2*w)^(32*b)),
      (Sat φ → LocalWires.Coherent (G.parallel (4*z)) (ZMod P)
        none (B.circuit ((2*w)^(32*b))) (B.index p)) ∧
      (¬ Sat φ → LocalWires.PassBound P (G.parallel (4*z))
        none (B.circuit ((2*w)^(32*b))) (B.index p)) := by
  refine c.built.to_tests B c.sizes.1 (fun y => (c.sizes.2 y).trans ?_) hw ds
  exact Nat.pow_le_pow_right c.positive (by have := c.large; omega)

#print axioms Bounded.advance
#print axioms Bounded.to_tests

end
end FlowShop.Game.Projection
