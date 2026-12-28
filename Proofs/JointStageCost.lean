import JointStage
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

def matrixBudget (H : SharpFlow.Tests.Ports.Numbered.Provider) (h z q : ℕ) :=
  let r := Compact.exponent h z (seedFactor depth alphabet)
  (q+2)^(4*(30+15*(r+4))) + (q+2)^(1+power H (4*r+13))

def stageBudget (H : SharpFlow.Tests.Ports.Numbered.Provider) (h z q : ℕ) :=
  (q+2)^LocalLegal.computeDegree h + matrixBudget H h z q

section
variable {i k a h z d L : ℕ} {F : Formula} {x v w : Bits}
    {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    (g : Compact F x v k (i+1) a h z)
    (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
    [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
    [DecidableEq (Fin (4*z) → g.M.Y)] [DecidableEq (Fin (4*z) → g.M.E)]
    (o : MatrixWork.Order g.game (g.enc p legal) (PathWork.ID 26 (i+2)))


theorem matrix_fee (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (prime : i = Prime.row (F.input x v k).length) (f : Paths i) :
    let s := o.build H f
    s.fee + o.graphs H ≤ matrixBudget H h z (F.input x v k).length := by
  intro s
  let r := Compact.exponent h z (seedFactor depth alphabet)
  have eq : i+1+1 = Prime.row (F.input x v k).length+2 := by omega
  have sizes := g.count p legal (cardinal i) (Z:=MatrixWork.Port) (U:=MatrixWork.Port)
    (Fintype.card_fin _) (Fintype.card_fin _)
  have jobs : s.count ≤ 2^(r*(i+2)) := s.size.le.trans sizes
  refine Nat.add_le_add (s.polynomial jobs eq) ?_
  rw [o.graphs_eq]
  exact walks_fee (T:=g.First p legal) (Z:=MatrixWork.Port) (U:=MatrixWork.Port)
    (Ω:=PathWork.ID 26 (i+2)) g.game (g.enc p legal) H sizes eq
end
variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : Work.Provider p)
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
    [DecidableEq s.P.I] [DecidableEq s.P.J]
    (m : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)



/-- This bound holds for every family, even when the supplied word
fails the universal test. The scheduling algorithm is charged separately. -/
theorem onFamily_bound (prime : i = Prime.row (F.input x v k).length) (f : Paths i)
    (d : ℕ) (A : Algorithm) :
    (onFamily H g s m legal f d A).2 ≤ matrixBudget H (overhead a p.A) z (F.input x v k).length := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)


  exact matrix_fee (finish g s) (numberedPorts g s) legal (showOrder g s m legal) H prime f
theorem stage_bound (prime : i = Prime.row (F.input x v k).length) (f : Paths i)
    (d : ℕ) (A : Algorithm) :
    (stage H g s m prime f d A).2 ≤ stageBudget H (overhead a p.A) z (F.input x v k).length := by
  unfold stage stageBudget
  dsimp only
  have h := (left_ok g s m prime).2
  split
  · exact Nat.add_le_add h (onFamily_bound H g s m _ prime f d A)
  · exact h.trans (Nat.le_add_right _ _)

end
end SharpFlow.Advice.Eliminate.Wiring
