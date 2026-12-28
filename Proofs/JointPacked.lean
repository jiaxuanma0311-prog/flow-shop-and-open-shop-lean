import JointTagReady
import JointTagInvoice
import CheckWorkComplete
import CheckWorkLink
import PathWorkFinish
import RouteMatchingSeeds
namespace SharpFlow.Advice.Eliminate.Wiring
open CheckWork FlowShop.CurrentPaths Seed Seed.Existence
open SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged
noncomputable section
set_option exponentiation.threshold 3000
set_option maxRecDepth 3000
set_option maxHeartbeats 1400000
variable {i d : ℕ} {x : Bits}

theorem works (i : ℕ) (x : Bits) :
    ValidTable format CheckWork.run i x ↔ x.length = numX i ∧ CheckWork.valid i x := by
  simp only [format,ValidTable,CheckWork.valid,CheckWork.run_eq]

theorem exists_table (i : ℕ) : ∃ x, ValidTable format CheckWork.run i x :=
  (CheckWork.exists_good i).imp fun x h => (works i x).mpr h

def cached (H : Provider) (i : ℕ) (x : Bits) :=
  PathWork.cached H 26 (i+2) (ordered i x)

def data (H : Provider) (ok : ValidTable format CheckWork.run i x) :
    PathWork.Data (cached H i x) 26 (i+2) :=
  PathWork.instantiate H (ordered i x) (by
    obtain ⟨f,fw,h⟩ := (CheckWork.check_complete i x).mp ((works i x).mp ok).2
    exact aligned fw h)

theorem cardinal (i : ℕ) :
    Fintype.card (PathWork.ID 26 (i+2)) ≤ 2^(seedFactor depth alphabet*(i+2)) := by
  rw [←Fintype.card_congr (PathWork.number 26 (i+2))]
  exact SharpFlow.Tests.Ports.Numbered.seed_size 26 (by omega)

theorem explicit_paths (H : Provider) (ok : ValidTable format CheckWork.run i x)
    (fit : Fits 501 100 d) (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2) :
    let v := data H ok
    let f := PathWork.family v (by decide : 2 ≤ 26) (by omega) big
    FamilyData f 1 d ∧
    (∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2)) ∧
    (∀ e, e < i+2 → ∀ (z : PathWork.ID 26 (i+2)) (j : Fin (Window.lengthAt (i+2) e)),
      (((PathWork.enumerate (cached H i x) 26 (i+2)).1[e]?.bind
        (fun row => row[z.val]?)).bind (fun l => l[j.val]?)) = some (f.path e z j)) := by
  intro v f
  have h : FamilyData f 1 d :=
    PathWork.actual v (by decide) (by omega) big (by decide) size fit
  exact ⟨h,FamilyData.path (by decide) (by simpa using fit.1) h,
    fun e he => PathWork.printed v (by decide) (by omega) big e he⟩
end
end SharpFlow.Advice.Eliminate.Wiring
