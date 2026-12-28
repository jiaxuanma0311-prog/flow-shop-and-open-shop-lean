import GapGameWorkRound
namespace FlowShop.Game.Projection.Bundle.Apply.Work
open Classical
noncomputable section
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
variable {M : Bundle} {u a h C k top N : ℕ} {V : Type} [Fintype V]
    {φ : (V → Bool) → Bool} (H : SharpFlow.Tests.Ports.Numbered.Provider)

namespace Round
variable (Q : Round M u a h C k) [DecidableEq M.E] [DecidableEq M.Y]

def nextGame (hu : 16 ≤ u) : Bundle :=
  letI := Q.eqR
  letI := Q.eqJ
  letI := Q.eqZ
  (Q.packet.lowered H hu).next hu

def due :=
  letI := Q.eqR
  letI := Q.eqJ
  letI := Q.eqZ
  Q.packet.bill H Q.fee + Trial.divisions (u^8)

theorem advance (hu : 16 ≤ u) (ha : 225 ≤ a) (cov : Covered M)
    (c : Bounded φ M.game top (u^8) a h) (exp : 25+8*a ≤ 6*h)
    (high : top ≤ N^8) (hs : u^8 ≤ top) (base : Fintype.card V ≤ N) :
    Maintained (Q.nextGame H hu) u a ∧
    Bounded φ (Q.nextGame H hu).game top u a h ∧
    Q.due H ≤ allowance H C k (cap N a h) + 4*(cap N a h)^2 := by
  letI := Q.eqR
  letI := Q.eqJ
  letI := Q.eqZ
  let r := Q.packet.lowered H hu
  have n := Q.packet.sizes hu cov c exp high hs base
  have trial := Trial.divisions_le (u^8)
  have limit : u^8 ≤ cap N a h := (Nat.le_self_pow (by omega : 30*a ≠ 0) _).trans n.circuit
  refine ⟨⟨next r hu,⟨Q.packet.tight H hu ha c.sizes Q.gates⟩⟩,?_,?_⟩
  · exact c.reduce r.D r.good r.dec r.step r.perm r.gap hu r.ds
      (r.coding hu) r.queries r.seeds exp r.pr r.limit
  exact Nat.add_le_add (Q.packet.paid H hu n Q.fee Q.small) (trial.trans (by gcongr))

end Round
end
end FlowShop.Game.Projection.Bundle.Apply.Work

