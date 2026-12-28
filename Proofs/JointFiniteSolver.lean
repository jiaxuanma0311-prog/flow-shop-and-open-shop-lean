import JointResultCost
import RouteMatchingSolver
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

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



variable {R : Quote.Solver} {c : ℕ}
def extra (h z c : ℕ) := Quote.exponent (Compact.exponent h z (seedFactor depth alphabet)) c

def submitQuote (f : Paths i) (d : ℕ) (R : Quote.Solver) : Bool × ℕ :=
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)

  let o := showOrder g s m legal
  let table := o.build H f
  let result := Quote.run R d (i+2) table.count table.matrix
  (result.1,(table.fee + o.graphs H) + result.2)

theorem quote_ok (prime : i = Prime.row (F.input x v k).length)
    (matchTime : Quote.Matches R A) (time : Quote.Timed R c) (f : Paths i) (d : ℕ) :
    let out := submitQuote H g s m legal f d R
    let ideal := onFamily H g s m legal f d (Quote.canonical A)
    out.1 = ideal.1 ∧
    out.2 ≤ ideal.2 + ((F.input x v k).length+2)^extra (overhead a p.A) z c := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)

  let o := showOrder g s m legal
  let table := o.build H f
  have eq : i+1+1 = Prime.row (F.input x v k).length+2 := by omega
  have cost := Quote.safe (finish g s) (numberedPorts g s) legal table matchTime time d
    (cardinal i) eq
  exact ⟨cost.1,Nat.add_le_add_left cost.2.1 _⟩

def orderCall (prime : i = Prime.row (F.input x v k).length)
    (f : Paths i) (d : ℕ) (R : Quote.Solver) : Bool × ℕ :=
  let a := admitLeft g s m
  if ok : a.1 = true then
    let t := submitQuote H g s m ((left_ok g s m prime).1.mp ok) f d R
    (t.1,a.2+t.2)
  else (false,a.2)

theorem orderCall_ok (prime : i = Prime.row (F.input x v k).length)
    (matchTime : Quote.Matches R A) (time : Quote.Timed R c) (f : Paths i) (d : ℕ) :
    let out := orderCall H g s m prime f d R
    let ideal := stage H g s m prime f d (Quote.canonical A)
    out.1 = ideal.1 ∧
    out.2 ≤ ideal.2 + ((F.input x v k).length+2)^extra (overhead a p.A) z c := by
  intro out ideal
  unfold out ideal orderCall stage
  dsimp only
  split
  · rename_i ok
    have paid := quote_ok H g s m ((left_ok g s m prime).1.mp ok) prime matchTime time f d
    dsimp only
    rw [Nat.add_assoc]
    exact ⟨paid.1,Nat.add_le_add_left paid.2 _⟩
  · exact ⟨rfl,Nat.le_add_right _ _⟩

end
end SharpFlow.Advice.Eliminate.Wiring
