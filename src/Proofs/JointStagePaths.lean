import RouteMatchingSafeCost
import JointStage

namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.CurrentPaths SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
set_option exponentiation.threshold 6000

variable {i q d : ℕ} {w : Bits}

def fetchPaths (H : Provider) (i : ℕ) (w : Bits) : Option (Paths i) × ℕ :=
  Safe.run (i+2) (2^PathWork.seedSize 26 (i+2)) (2^PathWork.depth 26 (i+2))
    (rawListing H i w)

theorem fetch_cost (H : Provider) (prime : i = Prime.row q) (w : Bits) :
    (fetchPaths H i w).2 ≤ (q+2)^Safe.degree (seedFactor depth alphabet) := by
  have n := cardinal i
  unfold PathWork.ID at n
  rw [Fintype.card_fin] at n
  have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) (PathWork.size_depth 26 (i+2))).trans n
  simp only [fetchPaths,Safe.run]
  exact Safe.polynomial (by omega : i+2 = Prime.row q+2) n lim
    (fun e _ => Joint.Family.space (Nat.sub_le (i+2) e) 26)

theorem fetch_ok (H : Provider) (good : ValidTable format CheckWork.run i w)
    (fit : Fits 501 100 d) (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2) :
    ∃ f : Paths i, (fetchPaths H i w).1 = some f ∧
      ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2) := by
  have e := emitted H good big
  rw [←raw_eq_list] at e
  have shape : (original H good big).size = 2^PathWork.depth 26 (i+2) := rfl
  have path := (explicit_paths H good fit big size).2.1
  obtain ⟨f,eq,_,_,valid⟩ := Safe.transfer (p:=1) (d:=d) shape e path
  refine ⟨f,?_,valid⟩
  simp only [fetchPaths,Safe.run]
  exact eq

end SharpFlow.Advice.Eliminate.Wiring
