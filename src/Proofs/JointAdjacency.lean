import JointOrderedCost
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered

/-- Input position, or a gate followed by its two incoming indices.
For negation the one predecessor may be repeated. -/
abbrev Node := ℕ ⊕ (Op × ℕ × ℕ)

structure DAG where
  m : ℕ
  gate : ℕ → Node
  out : ℕ

def NodeEval (x : Bits) (v : ℕ → Bool) : Node → Bool
  | .inl j => atBit x j
  | .inr (op,a,b) => op.apply (v a) (v b)

/-- Height is a witness of acyclicity, never queried by the program. -/
def DAG.Valid (G : DAG) :=
  G.out < G.m ∧ ∃ height : ℕ → ℕ, ∀ i, i < G.m →
    height i < G.m ∧ ∀ op a b, G.gate i = .inr (op,a,b) →
      a < G.m ∧ b < G.m ∧ height a < height i ∧ height b < height i

def DAG.Solution (G : DAG) (x : Bits) (y : Bool) :=
  ∃ v : ℕ → Bool, v G.out = y ∧ ∀ i, i < G.m → v i = NodeEval x v (G.gate i)

end SharpFlow.Advice.Eliminate.Wiring.Ordered
