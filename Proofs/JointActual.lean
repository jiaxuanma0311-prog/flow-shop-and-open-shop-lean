import JointBilled
import JointCounted
import JointNatural
import RouteMatchingSolverFinite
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

open SharpFlow.Tests.Ports.Numbered
variable {R : Quote.Solver} {c : ℕ}

def evaluate (r : Range p a z L (F.input x v k).length i)
    (w : Bits) (d : ℕ) (R : Quote.Solver) :=
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  withSolver u r.eq w d R

theorem evaluate_ok (r : Range p a z L (F.input x v k).length i)
    (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (length : w.length = CheckWork.numX i) (d : ℕ) :
    let out := evaluate H Q ds ok hz r w d R
    out.1 = (atScale H Q ds ok hz r w d (Quote.canonical A)).1 ∧
    out.2 ≤ allowance H D a z c (F.input x v k).length := by
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  exact bill_ok u r.eq matchTime time length d

def branch (d L : ℕ) (R : Quote.Solver) (i : ℕ) (b : Reader.Parsed) : Bool × ℕ :=
  let u := b.view
  let q := (u.F.input u.x u.v u.k).length
  if h : cutoff p a z L < q ∧ i = Prime.Search.rowIndex q ∧ u.w.length = CheckWork.numX i then
    evaluate H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d R
  else (false,0)

theorem conditional {t : Prop} [Decidable t] (f : t → Bool × ℕ) (g : t → Bool)
    (B : ℕ) (valid : ∀ h, (f h).1 = g h ∧ (f h).2 ≤ B) :
    let u := if h : t then f h else (false,0)
    u.1 = (if h : t then g h else false) ∧ u.2 ≤ B := by
  intro u
  unfold u
  split
  · exact valid _
  · exact ⟨rfl,Nat.zero_le _⟩

theorem branch_ok (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (d L i : ℕ) (b : Reader.Parsed) :
    let u := b.view
    let q := (u.F.input u.x u.v u.k).length
    let out := branch H Q ds ok hz d L R i b
    out.1 = mainBranch H Q ds ok hz d L (Quote.canonical A) i b ∧
    out.2 ≤ allowance H D a z c q := by
  intro u q out
  refine conditional (t:=cutoff p a z L < q ∧ i = Prime.Search.rowIndex q ∧
    u.w.length = CheckWork.numX i)
    (fun h => evaluate H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d R)
    (fun h => (atScale H Q ds ok hz (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
      (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) u.w d (Quote.canonical A)).1)
    (allowance H D a z c q) ?_
  intro h
  exact evaluate_ok (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k)
    H Q ds ok hz (above h.1 (h.2.1.trans (Prime.Search.query q).2.1)) matchTime time h.2.2 d

end
end SharpFlow.Advice.Eliminate.Wiring
