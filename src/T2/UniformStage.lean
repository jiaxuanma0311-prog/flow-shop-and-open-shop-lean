import T2.UniformReply
namespace SharpFlow.Advice.Eliminate.Wiring.Together
open Literature
open FinalT2 FinalT2.Uniform
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} [Fact (i+2).Prime]
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : Work.Provider p)
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
    [DecidableEq s.P.I] [DecidableEq s.P.J]
    (m : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)


theorem onFamily_correct (_prime : i = Prime.row (F.input x v k).length)
    (f : Paths i) (fd : 1 ≤ d)
    (paths : ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : OnGenerated A L 1 (Closing.FromSAT.Den p a z d) (FinalT2.mExponent p a z)) :
    (onFamily H g s m legal f d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)

  have hit := uniform_reply (finish g s) (numberedPorts g s)
    legal (showOrder g s m legal) H f (cardinal i) large threshold
    (by decide : 0 < 1) fd paths quality
  exact hit

theorem stage_correct (prime : i = Prime.row (F.input x v k).length)
    (f : Paths i) (fd : 1 ≤ d)
    (paths : ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : OnGenerated A L 1 (Closing.FromSAT.Den p a z d) (FinalT2.mExponent p a z)) :
    (stage H g s m prime f d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  unfold stage
  dsimp only
  split
  · exact onFamily_correct H g s m _ prime f fd paths large threshold quality
  · rename_i no
    have bad := mt (left_ok g s m prime).1.mpr no
    rw [← predicate_iff]
    have impossible : ¬ FlowShop.Game.Projection.Sat (predicate F x v k) := by
      intro yes
      obtain ⟨a,_,ok,_⟩ := g.chain.built.separates.1 yes
      exact bad (fun y => ⟨a y,ok y⟩)
    simp [impossible]


end
section
variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} [Fact (i+2).Prime]
    {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {D : Work.Provider p}
    (r : Work.Build.Result H D F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

theorem answer_ok (f : Paths i) (fd : 1 ≤ d)
    (paths : ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : OnGenerated A L 1 (Closing.FromSAT.Den p a z d) (FinalT2.mExponent p a z)) :
    (answer r prime f d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  exact stage_correct H r.compact r.source.state r.source.masks prime f fd paths large threshold quality

theorem execute_ok (fit : Fits 501 100 d)
    (good : ValidTable format CheckWork.run i w)
    (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2)
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : OnGenerated A L 1 (Closing.FromSAT.Den p a z d) (FinalT2.mExponent p a z)) :
    (execute r prime w d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  exact filter_ok (s:=(fetchPaths H i w).1)
    (p:=fun f => ∀ e, e < i+2 → Window.PathBound (f.path e) 1 d f.size (i+2))
    (fun f => answer r prime f d A) (fetch_ok H good fit big size)
    (fun f paths => answer_ok r prime f (by have := fit.1; omega) paths large threshold quality)

end
section
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {i k q a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

theorem scale_ok (r : Range p a z L (F.input x v k).length i)
    (fit : Fits 501 100 d) (good : ValidTable format CheckWork.run i w)
    (quality : OnGenerated A L 1 (Den p a z d) (FinalT2.mExponent p a z)) :
    (atScale H Q ds ok hz r w d A).1 = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  letI : Fact (i+2).Prime := ⟨r.prime⟩
  let u := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
  exact execute_ok u r.eq fit good r.big r.size r.large r.threshold quality

theorem main_ok (fit : Fits 501 100 d) (quality : OnGenerated A L 1 (Den p a z d) (FinalT2.mExponent p a z)) :
    Succeeds (cutoff p a z L) (mainBranch H Q ds ok hz d L A) := by
  intro b u q gt valid
  have eq := (Prime.Search.query q).2.1
  have check : cutoff p a z L < q ∧ Prime.row q = Prime.Search.rowIndex q ∧
      u.w.length = CheckWork.numX (Prime.row q) := ⟨gt,eq.symm,valid.1⟩
  unfold mainBranch
  dsimp only
  rw [dif_pos check]
  exact scale_ok (F:=u.F) (x:=u.x) (v:=u.v) (k:=u.k) H Q ds ok hz (above gt rfl) fit valid quality

theorem correct (fit : Fits 501 100 d)
    (quality : OnGenerated A L 1 (Den p a z d) (FinalT2.mExponent p a z))
    (good : ValidTable format CheckWork.run (Prime.row (F.input x v k).length) w) :
    let q := (F.input x v k).length
    program H Q ds ok hz d L A (word false q [] (F.input x v k ++ w)) = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true :=
  agreed (main_ok H Q ds ok hz fit quality) F x v k w good


#print axioms correct
end
end
end SharpFlow.Advice.Eliminate.Wiring.Together
