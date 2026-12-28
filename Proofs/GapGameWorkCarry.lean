import GapGameWorkOrder

namespace FlowShop.Game.Projection.Bundle.Apply.Work
open Classical
noncomputable section
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {M : Bundle} {u a A C k : ℕ} {P : Tight M (u^8) a}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)

def Batch.carry (b : Batch P) (J : Index P.J)
    (D : Decoder (length (u^8) a) (u^8) A C k (M.S × Bool))
    (ha : 225 ≤ a) (hu : 16 ≤ u) (dim : degree (length (u^8) a) A + 4 ≤ u^4)
    (old : M.game.LocalSizes (u^8) a) :
    State ((b.round D H ha hu dim).nextGame H hu) u a := by
  let q := b.round D H ha hu dim
  letI := q.eqR
  letI := q.eqJ
  letI := q.eqZ
  let e : Index q.r.J := D.query
  let i : Index q.gates.I :=
    Index.layout (Batch.guardedLength P D) (degree (length (u^8) a) A) D.query J
  let c : Index q.gates.C := J
  let r := q.packet.lowered H hu
  exact ⟨q.packet.tight H hu ha old q.gates,q.packet.orderOf H hu,
    Index.tape (r:=r) e i c,Index.field r.q,next r hu⟩

theorem State.descriptions (s : State M (u^8) a) (ht : 16 ≤ u^8) (ha : 225 ≤ a) :
    ∃ b : Batch s.P, b.o = s.order ∧ b.I = s.I := by
  obtain ⟨b⟩ := Batch.exists_at s.P ht ha s.order s.I s.cover
  exact ⟨⟨s.order,s.I,s.cover,b.code⟩,rfl,rfl⟩

end
end FlowShop.Game.Projection.Bundle.Apply.Work

