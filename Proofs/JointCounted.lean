import JointResultCost
import JointProgram
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {i k q a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)


def branchCost (r : Range p a z L (F.input x v k).length i)
    (w : Bits) (d : ℕ) (A : Algorithm) :=
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  total u r.eq w d A

theorem branchCost_le (r : Range p a z L (F.input x v k).length i)
    (len : w.length = CheckWork.numX i) (d : ℕ) (A : Algorithm) :
    branchCost H Q ds ok hz r w d A ≤ reserve H D a z (F.input x v k).length := by
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  exact paid u r.eq len d A

def reported (d L : ℕ) (A : Algorithm) (i : ℕ) (b : Reader.Parsed) : Bool × ℕ :=
  let u := b.view
  let q := (u.F.input u.x u.v u.k).length
  if h : cutoff p a z L < q ∧ i = Prime.Search.rowIndex q ∧ u.w.length = CheckWork.numX i then
    ((atScale H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d A).1,branchCost H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d A)
  else (false,0)


theorem report_case {t : Prop} [Decidable t] (f : t → Bool) (g : t → ℕ)
    (bound : ℕ) (ok : ∀ ht, g ht ≤ bound) :
    let r := if ht : t then (f ht,g ht) else (false,0)
    r.1 = (if ht : t then f ht else false) ∧ r.2 ≤ bound := by
  intro r
  by_cases h : t
  · simp only [r,dif_pos h]
    exact ⟨trivial,ok h⟩
  · simp [r,h]

theorem report (d L : ℕ) (A : Algorithm) (i : ℕ) (b : Reader.Parsed) :
    let u := b.view
    let q := (u.F.input u.x u.v u.k).length
    let out := reported H Q ds ok hz d L A i b
    out.1 = mainBranch H Q ds ok hz d L A i b ∧ out.2 ≤ reserve H D a z q := by
  intro u q out
  refine report_case (t:=cutoff p a z L < q ∧ i = Prime.Search.rowIndex q ∧
    u.w.length = CheckWork.numX i)
    (fun h => (atScale H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d A).1)
    (fun h => branchCost H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d A)
    (reserve H D a z q) ?_
  intro h
  exact branchCost_le (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
    H Q ds ok hz (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) h.2.2 d A

theorem selected :
    ∃ e, ∀ (d L : ℕ) (A : Algorithm) (i : ℕ) (b : Reader.Parsed),
      let u := b.view
      let q := (u.F.input u.x u.v u.k).length
      let out := reported H Q ds ok hz d L A i b
      out.1 = mainBranch H Q ds ok hz d L A i b ∧ out.2 ≤ (q+2)^e := by
  obtain ⟨e,le⟩ := reserve_small H D a z
  refine ⟨e,fun d L A i b => ?_⟩
  have r := report H Q ds ok hz d L A i b
  exact ⟨r.1,r.2.trans (le _)⟩

end
end SharpFlow.Advice.Eliminate.Wiring
