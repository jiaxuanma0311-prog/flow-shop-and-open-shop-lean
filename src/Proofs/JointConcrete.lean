import JointStageResult
import JointStageCost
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

structure Range (p : Parameters) (a z L q i : ℕ) : Prop where
  prime : (i+2).Prime
  eq : i = Prime.row q
  localSize : (minimum p a)^z ≤ i+2
  lower : i+2 ≤ q
  upper : q ≤ 2^(i+2)
  big : 240*depth ≤ i+2
  size : Joint.Orders.threshold 26 ≤ i+2
  large : 512 ≤ i+2
  threshold : L ≤ i+2

theorem above (gt : cutoff p a z L < q) (eq : i = Prime.row q) :
    Range p a z L q i := by
  subst i
  obtain ⟨pr,lo,le,hi⟩ := Prime.scale (M:=bound p a z L) (q:=q) gt
  obtain ⟨base,size,threshold,large,big⟩ := Sources.parts
    (Joint.Orders.threshold 26) ((minimum p a)^z) L 512 (240*depth) (Prime.row q+2) lo
  exact ⟨pr,rfl,size,le,hi,big,base,large,threshold⟩

def atScale (r : Range p a z L (F.input x v k).length i)
    (w : Bits) (d : ℕ) (A : Algorithm) :=
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  execute u r.eq w d A

theorem scale_ok (r : Range p a z L (F.input x v k).length i)
    (fit : Fits 501 100 d) (good : ValidTable format CheckWork.run i w)
    (quality : Guarantees A j L 1 (Den p a z d)) :
    (atScale H Q ds ok hz r w d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  exact execute_ok u r.eq fit good r.big r.size r.large r.threshold quality

def mainBranch (d L : ℕ) (A : Algorithm) (i : ℕ) (b : Reader.Parsed) : Bool :=
  let u := b.view
  let q := (u.F.input u.x u.v u.k).length
  if h : cutoff p a z L < q ∧ i = Prime.Search.rowIndex q ∧ u.w.length = CheckWork.numX i then
    (atScale H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d A).1
  else false

theorem main_ok (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d)) :
    Succeeds (cutoff p a z L) (mainBranch H Q ds ok hz d L A) := by
  intro b u q gt valid
  have eq := (Prime.Search.query q).2.1
  have check : cutoff p a z L < q ∧ Prime.row q = Prime.Search.rowIndex q ∧
      u.w.length = CheckWork.numX (Prime.row q) := ⟨gt,eq.symm,valid.1⟩
  unfold mainBranch
  dsimp only
  rw [dif_pos check]
  exact scale_ok (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k) H Q ds ok hz (above gt rfl) fit valid quality

end
end SharpFlow.Advice.Eliminate.Wiring
