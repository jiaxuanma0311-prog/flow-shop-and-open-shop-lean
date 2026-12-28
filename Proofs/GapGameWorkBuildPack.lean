import GapGameWorkBuildDirect
import GapGameWorkBuildTransfer
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6000

namespace Mask
variable {M : Bundle} {u a h : ℕ} {r : M.Input u a h} {I C : Type}
  [Fintype I] [DecidableEq I] [DecidableEq r.J]
def machineDirect (B : Check r I C) (hu : 16 ≤ u) (e : M.E) (seed : r.R)
    (m : Mask (B.net e seed)) :
    Mask (B.machineDirect hu e seed) := by
  letI := m.band
  letI := m.bnot
  letI := m.copy
  letI := m.one
  letI := m.zero
  letI : Fintype (ZMod r.q) := inferInstance
  letI : DecidableEq (Check.Cell r I) := inferInstance
  constructor <;> intros <;> simp only [Check.machineDirect] <;> infer_instance

def presentationDirect [DecidableEq M.Y] [Fintype C] [DecidableEq C]
    (B : Check r I C) (hu : 16 ≤ u) (p : Addresses M ((u^8)^24))
    (m : ∀ e seed, Mask (B.net e seed))
    (x : r.R × M.Y) : Mask (((B.rowDirect hu).presentation p).net x) :=
  bank (B.rowDirect hu) p x (fun e => machineDirect B hu e x.1 (m e x.1))

end Mask

variable {M : Bundle} {u a h C k : ℕ}
    [DecidableEq M.E] [DecidableEq M.Y] (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (q : Round M u a h C k) (hu : 16 ≤ u) (ha : 225 ≤ a) (old : M.game.LocalSizes (u^8) a)

noncomputable def directGame : Tight (q.nextGame H hu) u a :=
  letI := q.eqR
  letI := q.eqJ
  letI := q.eqZ
  { q.packet.tight H hu ha old q.gates with
    net := ((q.packet.check H hu q.gates).localCheck.rowDirect hu).presentation
      (q.packet.source.address old) }

/-- Both constructions use the same stored address for each output,
    even though unused transitions need not agree. -/
theorem direct_pin (e : (q.nextGame H hu).E) (j : ZMod q.r.q) :
    letI := q.eqR
    letI := q.eqJ
    letI := q.eqZ
    (directGame H q hu ha old).net.wires e j =
      (q.packet.tight H hu ha old q.gates).net.wires e j := rfl

def directMasks [DecidableEq q.gates.I] [DecidableEq q.gates.C]
    (m : ∀ e seed, Mask (q.gates.localCheck.net e seed)) :
    ∀ x, Mask ((directGame H q hu ha old).net.net x) :=
  letI := q.eqJ
  Mask.presentationDirect q.gates.localCheck hu (q.packet.source.address old) m

#print axioms directMasks
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
