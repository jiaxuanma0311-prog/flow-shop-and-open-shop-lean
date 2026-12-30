import GapGameWorkSize
import GapGameWorkAddress

namespace FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered
variable {M : Bundle} {u a h top N : ℕ} {V : Type} [Fintype V]
  {φ : (V → Bool) → Bool}

def allowance (H : Provider) (C k m : ℕ) :=
  m * (C*(m+1)^k) + Ports.fee H m m m +
    128*(m+1)*(m+1)*(m+1)*(m+1)

def envelope (H : Provider) (C k N a h : ℕ) :=
  N^8 * allowance H C k (cap N a h)

/-- Exact polynomial identity, without placing the number of
    composition rounds in a polynomial exponent. -/
theorem polynomial (H : Provider) (C k a h : ℕ) :
    ∃ R : Polynomial ℕ, ∀ N, envelope H C k N a h = R.eval N := by
  let A := (Polynomial.X + 1 : Polynomial ℕ)^(1+8*h+240*a)
  let K := Polynomial.C (R:=ℕ)
  let port := A * (K (H.constant + 136) * (A + A + 1) ^ (H.exponent + 8) +
    K 16*(A+1) + (A*A)*(K 16*(A+1))) + K 8*A+1
  refine ⟨Polynomial.X^8 * (A * (K C*(A+1)^k) + port +
    K 128*(A+1)*(A+1)*(A+1)*(A+1)),fun N => ?_⟩
  simp only [envelope,allowance,Ports.fee,cap,A,K,port,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]

namespace Packet
variable {r : M.Input u a h} (P : Packet r) (H : Provider)
    [DecidableEq M.E] [DecidableEq r.R] [DecidableEq r.J] [DecidableEq r.Z]

/-- FHY is charged once per old left vertex, and the port table
    once for every nonempty query fibre. The final term charges a
    linear search on the dictionaries per emitted incidence, and per
    output pin. Here symbols and indices are integer registers. -/
def writeCost (P : Packet r) :=
  128 * (P.allEdges.items.length + 1) * (r.q + 1) *
    (P.rows.items.length + 1) * (degreeOf u + 1)

def bill (localFee : M.X → ℕ) :=
  (P.source.X.items.map localFee).sum + (P.store H).2 + P.writeCost

theorem paid (hu : 16 ≤ u) (b : Sizes P N)
    {C k : ℕ} (localFee : M.X → ℕ)
    (cost : ∀ x, localFee x ≤ C * (length (u^8) a + 1)^k) :
    P.bill H localFee ≤ allowance H C k (cap N a h) := by
  have vs := b.vertices
  have rs := b.queries
  have zs := b.fibres
  have ds := b.degree
  have q := b.field
  have out := b.output
  have loc := b.circuit
  have row := P.source.X.sum_bound localFee cost
  have graph := Ports.bound H P.rows P.Z r.D.compose.right hu
  refine (Nat.add_le_add (Nat.add_le_add row graph) le_rfl).trans ?_
  unfold allowance Ports.fee writeCost
  gcongr

end Packet
end FlowShop.Game.Projection.Bundle.Apply.Work

