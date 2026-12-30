import JointStagePaths
import GapGameWorkBuildFinal
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {D : Work.Provider p}
    (r : Work.Build.Result H D F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

def answer (f : Paths i) (d : ℕ) (A : Algorithm) : Bool × ℕ :=
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  stage H r.compact r.source.state r.source.masks prime f d A

theorem answer_ok (f : Paths i) (fd : 1 ≤ d)
    (paths : ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : Guarantees A j L 1 (Closing.FromSAT.Den p a z d)) :
    (answer r prime f d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  exact stage_correct H r.compact r.source.state r.source.masks prime f fd paths large threshold quality

/-- No universal table test is performed on this branch. -/
def orReject {X : Type} (f : X → Bool × ℕ) : Option X → Bool × ℕ
  | none => (false,0)
  | some x => f x

theorem filter_ok {X : Type} {s : Option X} {p : X → Prop} {q : Prop}
    (f : X → Bool × ℕ) (ok : ∃ x, s = some x ∧ p x)
    (transfer : ∀ x, p x → ((f x).1 = true ↔ q)) :
    (orReject f s).1 = true ↔ q := by
  obtain ⟨x,rfl,hx⟩ := ok
  exact transfer x hx

def execute (w : Bits) (d : ℕ) (A : Algorithm) : Bool × ℕ :=
  orReject (fun f => answer r prime f d A) (fetchPaths H i w).1

theorem execute_ok (fit : Fits 501 100 d)
    (good : ValidTable format CheckWork.run i w)
    (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2)
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : Guarantees A j L 1 (Closing.FromSAT.Den p a z d)) :
    (execute r prime w d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  exact filter_ok (s:=(fetchPaths H i w).1)
    (p:=fun f => ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (fun f => answer r prime f d A) (fetch_ok H good fit big size)
    (fun f paths => answer_ok r prime f (by have := fit.1; omega) paths large threshold quality)
end
end SharpFlow.Advice.Eliminate.Wiring
