import JointUnpack
import GapGameWorkBuildQuery

namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open CheckWork
noncomputable section
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000
variable {p : Parameters} (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : Work.Provider p) (a z : ℕ)

theorem eval_small (P : Polynomial ℕ) : Small (fun q => P.eval q) := by
  induction P using Polynomial.induction_on' with
  | add U V hu hv =>
    simp only [Polynomial.eval_add]
    exact hu.add hv
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    have id : Small (fun q => q) := Small.par.mono (fun q => Nat.le_add_right _ _)
    exact (Small.const c).mul (id.pow n)

theorem build_small : Small (fun q => Work.Build.total H D q a) := by
  obtain ⟨P,h⟩ := Work.Build.polynomial_total H D a
  exact (eval_small P).mono fun q => (h q).le

def budget (q : ℕ) := rowCost q + emitFee (Prime.Search.rowIndex q) +
  Work.Build.total H D q a + workLimit H (overhead a p.A) z q

theorem budget_small : Small (budget H D a z) :=
  ((row_work.add unpack_small).add (build_small H D a)).add (limit_small H _ z)

theorem within {q i : ℕ} {x : Bits} {visits : List ℕ} {matrixCost : ℕ}
    (row : i = Prime.row q) (len : x.length = numX i)
    (paid : visits.sum ≤ Work.Build.total H D q a)
    (out : price H i x + matrixCost ≤ workLimit H (overhead a p.A) z q) :
    rowCost q + materialTime i x + visits.sum + (price H i x + matrixCost) ≤
      budget H D a z q := by
  unfold budget
  rw [(Prime.Search.query q).2.1,←row]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (material_bound i x len) _) paid) out

end
end SharpFlow.Advice.Eliminate.Wiring
