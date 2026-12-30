import JointTagOrdered
import PathWorkReady
import JointTagSplit
namespace SharpFlow.Advice.Eliminate.Wiring
open CheckWork FlowShop.CurrentPaths Seed Seed.Existence
open SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged
noncomputable section
set_option exponentiation.threshold 3000
set_option maxRecDepth 2800
set_option maxHeartbeats 1100000

def format : Format := ⟨numX,numY⟩
theorem available_bits : format.bounds 2641 := by
  intro i
  exact ⟨(lengths i).1,(lengths i).2.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

variable {i d : ℕ} {x : Bits}

/-- The same symbol array is used by the checker and the path
generator; the old numbering occurs only inside a correctness proof. -/
theorem from_array (H : Provider)
    (clean : ∃ f : Letters i, Stores x f ∧ (S i).goodTable (oldX i f))
    (fit : Fits 501 100 d) (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2) :
    ∃ v : PathWork.Data (PathWork.cached H 26 (i+2) (ordered i x)) 26 (i+2),
      let R := PathWork.concrete v (by decide : 2 ≤ 26) (by omega) big
      Ready (by decide : 2 ≤ 26) (by omega) R ∧ Claims R ∧ EntropyFor R ∧ Nonempty (R.Estimates 1 d) := by
  obtain ⟨f,fw,ok⟩ := clean
  let v := PathWork.instantiate H _ (aligned fw ok)
  refine ⟨v,?_⟩
  intro R
  have ready : Ready (by decide : 2 ≤ 26) (by omega) R := PathWork.ready v
  have cap := ready.capacity big fit (closed_local big size R ready ready.claims)
  exact ⟨ready,ready.claims,ready.claim_A3_average (by decide) big size,⟨ready.estimates cap⟩⟩
end
end SharpFlow.Advice.Eliminate.Wiring
