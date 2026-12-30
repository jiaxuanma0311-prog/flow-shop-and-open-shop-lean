import UniformWorkMatrix
import UniformWorkFront
import UniformWorkLegal
import JointPaidAction
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring
noncomputable section
set_option exponentiation.threshold 6000

variable {p : Parameters} {a z d L : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)


variable {f : Quote.Dense → Quote.Rational.Answer}
def Positive (f : Quote.Dense → Quote.Rational.Answer) :=
  ∀ t M n, Quote.Shape M n t → 2 ≤ n → n ≤ M →
    Restricted (Quote.read t) M n → 0 < (f t).denominator

def Prices (charge : W → W) (f : Quote.Dense → Quote.Rational.Answer) (d : ℕ) :=
  ∀ {n i : ℕ} (a : Choices n (i+2)) (full : a.fullSpectrum) (t : Quote.Dense),
  t = ((((List.range a.count).map (fun r =>
          (List.range n).map ((a.routes full).matrix r))).map List.toArray).toArray) →
  Quote.Shape a.count n t → 2 ≤ n → n ≤ a.count → Restricted (Quote.read t) a.count n →
  i+2 ≤ n → charge (.pair (.nat i) (encChoices a)) =
    W.bit (Quote.run (Quote.Rational.solver f) d (i+2) n t).1

/-- The answer is shared between the two binary projections. The
algorithm itself is called only in the promise branch of the guard. -/
theorem price_program (h : CheckOps m) (hf : RationalProgram m f) (pos : Positive f) (d : ℕ) :
    ∃ charge, m.poly charge ∧ Prices charge f d := by
  obtain ⟨g,hg,eq⟩ := Machines.matrix_program h
  obtain ⟨pay,hp,answer⟩ := quote_program h hf pos d
  refine ⟨_,m.compose (m.pair (m.left m.identity) (m.compose (m.right m.identity) hg)) hp,?_⟩
  intro n i a full t mat shape lo hi rest lev
  change pay (.pair (.nat i) (g (encChoices a))) = _
  rw [eq a full,←mat]
  exact answer t _ _ _ shape lo hi rest lev

namespace Terminal
variable {i k : ℕ} {F : Formula} {x v : Bits} [Fact (i+2).Prime]
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
    [DecidableEq s.P.I] [DecidableEq s.P.J]
    (masks : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)

def packet (u : Wiring.Paths i) : W :=
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let table := (showOrder g s masks legal).build H u
  .pair (.nat i) (encChoices table.choices)

private theorem pack_first {s : W} {x : Bool × ℕ} (eq : s = W.bit x.1)
    (bill : ℕ) : s = firstBit (x.1,bill) := eq

theorem submit {charge : W → W} (correct : Prices charge f d) (u : Wiring.Paths i) :
    charge (packet H g s masks legal u) =
      firstBit (submitQuote H g s masks legal u d (Quote.Rational.solver f)) := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let t := (showOrder g s masks legal).build H u
  have loaded := Quote.loaded t
  have out := correct (i:=i) (n:=t.count) t.choices t.spectrum t.matrix t.matrix_spec loaded.1 t.two t.route.n_le
    loaded.2 t.level_le
  exact pack_first (x:=Quote.run (Quote.Rational.solver f) d (i+2) t.count t.matrix) out ((t.fee+(showOrder g s masks legal).graphs H)+(Quote.run (Quote.Rational.solver f) d (i+2) t.count t.matrix).2)

end Terminal
end
end SharpFlow.Advice.Eliminate.UniformWork

