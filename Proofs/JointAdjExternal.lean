import JointAdjInterpret

namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
open CheckWork
set_option maxHeartbeats 550000

/-- External statements, restricted to the direction used here.
P is the standard class of deterministic polynomial-time languages.
I indexes fixed logarithmic-space algorithms for the three queries,
with billed outputs at unary length n+1, never an advice string.
See Arora and Barak (January 2007 draft), 6.5, 6.7 and 4.3. -/
structure CircuitLiterature {I : Type} (P : Set Bits → Prop)
    (access : I → ℕ → Access) : Prop where
  uniform : ∀ f : Bits → Bool, P {x | f x = true} →
    ∃ i, Describes (access i) f
  queries : ∀ i, Small (fun n => (access i n).size.1) →
    ∃ c : ℕ, ∀ n, (access i n).Timed (2^(((n+2).log2+1)*c))

theorem log_fee (c : ℕ) :
    Small (fun n => 2^(((n+2).log2+1)*c)) := by
  apply ((Small.par.mul (Small.const 2)).pow c).mono
  intro n
  rw [pow_mul,pow_succ]
  exact Nat.pow_le_pow_left
    (Nat.mul_le_mul_right 2 (Nat.log2_self_le (n:=n+2) (by omega))) _

/-- Application only to a language with a proof of membership in P.
The witness is a single index for queries at every length. -/
theorem use_circuits {I : Type} {P : Set Bits → Prop} {access : I → ℕ → Access}
    (lib : CircuitLiterature P access) {f : Bits → Bool}
    (inP : P {x | f x = true}) (empty : f [] = false) (step : Transfer f) :
    ∃ i, Describes (access i) f ∧ Invoice.Solves (emit (tableFor (access i))) := by
  obtain ⟨i,desc⟩ := lib.uniform f inP
  obtain ⟨c,queries⟩ := lib.queries i desc.size
  exact ⟨i,desc,from_graph desc empty (log_fee c) queries step⟩

end SharpFlow.Advice.Eliminate.Wiring.Ordered
