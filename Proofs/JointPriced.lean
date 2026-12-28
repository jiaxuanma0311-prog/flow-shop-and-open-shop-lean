import JointIntegrated
import PathWorkMain
import MatrixWorkMain
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.CurrentPaths SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
set_option exponentiation.threshold 3000
variable {i q d : ℕ} {x : Bits}

def listing (H : Provider) (i : ℕ) (x : Bits) :=
  PathWork.compilePaths H 26 (i+2) (ordered i x)

def price (H : Provider) (i : ℕ) (x : Bits) :=
  CheckWork.R i * CheckWork.W i * CheckWork.A i + PathWork.bill H 26 (i+2) (ordered i x)

def listDegree (H : Provider) := 4*(PathWork.Exp.complete H 26).c
theorem price_le (H : Provider) (x : Bits) (prime : i = Prime.row q) :
    price H i x ≤ (q+2)^(2*2641) + (q+2)^listDegree H := by
  have hi : i+2 ≤ (q+2)^2 := by
    rw [prime]
    have h := Prime.fits q q le_rfl
    unfold Prime.slots Prime.bits at h
    nlinarith [Nat.log2_le_self (q-1),Nat.sub_le q 1]
  refine Nat.add_le_add ((read_cost i).trans ?_) ((PathWork.bill_bound H 26 (i+2) (by omega) (ordered i x)).trans ?_)
  · rw [pow_mul]; exact Nat.pow_le_pow_left hi _
  · unfold listDegree
    rw [Nat.mul_comm _ (i+2),pow_mul,prime,pow_mul]
    exact Nat.pow_le_pow_left (Prime.radix_bound q) _

def original (H : Provider) (ok : ValidTable format CheckWork.run i x) (big : 240*depth ≤ i+2) :=
  PathWork.family (data H ok) (by decide : 2 ≤ 26) (by omega) big

theorem emitted (H : Provider) (ok : ValidTable format CheckWork.run i x) (big : 240*depth ≤ i+2) :
    MatrixWork.Realizes (listing H i x) (original H ok big) := by
  intro e he z j
  change PathWork.readPath (listing H i x) e z.val j.val = _
  rw [listing,PathWork.compilePaths,PathWork.flatten_at]
  exact PathWork.printed (data H ok) (by decide) (by omega) big e he z j

def loaded (H : Provider) (ok : ValidTable format CheckWork.run i x) (big : 240*depth ≤ i+2) :=
  MatrixWork.replay (i+2) _ (original H ok big).size (listing H i x)
    ⟨original H ok big,rfl,emitted H ok big⟩

theorem loaded_ok (H : Provider) (ok : ValidTable format CheckWork.run i x)
    (fit : Fits 501 100 d) (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2) :
    let f := loaded H ok big
    ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2) := by
  intro f
  exact MatrixWork.replay_bound rfl (emitted H ok big) (explicit_paths H ok fit big size).2.1

end
end SharpFlow.Advice.Eliminate.Wiring
