import GapGameWorkBuildRound
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open Classical
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
noncomputable section

variable {M : Bundle} {u a A C k : ℕ} {s : State M (u^8) a}
    [DecidableEq M.X] [DecidableEq M.E] [DecidableEq s.P.I]
    [DecidableEq M.S] [DecidableEq s.P.J]
    (b : Data s) (D : Decoder (length (u^8) a) (u^8) A C k (M.S × Bool))
    (key : Key D.D D.number)


    (H : SharpFlow.Tests.Ports.Numbered.Provider)

def Data.carry
    (ha : 225 ≤ a) (hu : 16 ≤ u) (dim : degree (length (u^8) a) A + 4 ≤ u^4)
    (old : M.game.LocalSizes (u^8) a) :
    State ((b.round D key H ha hu dim).nextGame H hu) u a := by
  let q := b.round D key H ha hu dim
  letI := q.eqR
  letI := q.eqJ
  letI := q.eqZ
  let e : Index q.r.J := D.query
  let i : Index q.gates.I :=
    Index.layout (Batch.guardedLength s.P D) (degree (length (u^8) a) A) D.query s.J
  let c : Index q.gates.C := s.J
  let r := q.packet.lowered H hu
  exact ⟨q.packet.tight H hu ha old q.gates,q.packet.orderOf H hu,
    Index.tape (r:=r) e i c,Index.field r.q,next r hu⟩

/-- Number of bits charged for all old-vertex descriptions.
    The NAND list and the slot order here are those read by Data.run. -/
def Data.volume :=
  (s.order.X.items.map fun x => records (b.gates x) * (4+2*(u^8)^a)).sum

variable {top N : ℕ} {V : Type} [Fintype V] {φ : (V → Bool) → Bool}
omit [DecidableEq M.E] [DecidableEq s.P.I] [DecidableEq M.S] [DecidableEq s.P.J] in
theorem Data.payload_bound {h : ℕ} (hu : 16 ≤ u) (ha : 225 ≤ a)
    (c : Bounded φ M.game top (u^8) a h)
    (high : top ≤ N^8) (hs : u^8 ≤ top) (base : Fintype.card V ≤ N) :
    b.volume ≤ (cap N a h)^2 := by
  have ht : 16 ≤ u^8 := hu.trans (Nat.le_self_pow (by decide) _)
  have size : s.order.X.items.length ≤ cap N a h :=
    s.order.X.size.le.trans ((left_cap s.cover).trans (edge_cap (M:=M) c high base))
  rw [sq]
  exact (s.order.X.sum_bound _ (fun x => (b.description ht ha x).size)).trans
    (Nat.mul_le_mul size (length_cap high hs))

theorem Data.advance (ha : 225 ≤ a) (hu : 16 ≤ u)
    (dim : degree (length (u^8) a) A + 4 ≤ u^4)
    (c : Bounded φ M.game top (u^8) a (overhead a A))
    (high : top ≤ N^8) (hs : u^8 ≤ top) (base : Fintype.card V ≤ N) :
    let q := b.round D key H ha hu dim
    Bounded φ (q.nextGame H hu).game top u a (overhead a A) ∧
    q.due H + b.volume ≤ allowance H C k (cap N a (overhead a A)) +
        5*(cap N a (overhead a A))^2 := by
  let q := b.round D key H ha hu dim
  obtain ⟨_,chain,fee⟩ := q.advance H hu ha s.cover c (enough ha) high hs base
  have size := b.payload_bound hu ha c high hs base
  refine ⟨chain,?_⟩
  change q.due H + b.volume ≤ _
  exact (Nat.add_le_add fee size).trans (by omega)

#print axioms Data.advance
end
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
