import T2.UniformStage
import T2.Results
import T2.Lifting

namespace FinalT2.Results
open SharpFlow FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring Wiring.Threshold Wiring.Padding Closing Closing.FromSAT Closing.Codec
open FlowShop.Game.Projection.Bundle.Apply Literature Traversal
open Sampling.Flexible.Tagged FlowShop.CurrentPaths
open FinalT2.Uniform
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 12000
set_option exponentiation.threshold 10000

variable {D NP : Class} {M : Native D} {rules : Rules M}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {p : Parameters}
    {E : Work.Provider p} {Q : Work.Build.Tables E}

/-- Either the constructed decision procedure yields a uniform search for
the tables, or the approximation bound already fails on the route matrices.
The successful search is converted to a single explicit instance below. -/
theorem alternative (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    FastNP rules ∨ ∃ (c : ℝ) (b : ℕ), 0 < c ∧ ∀ start, ExplicitProgram M start → Detailed start c b := by
  by_cases quick : FastNP rules
  · exact Or.inl quick
  right
  obtain ⟨a,z,d,fit,hz,bound,pos⟩ := constants p
  have dn : 0 < Den p a z d :=
    positive_denominator _ _ _ _ (by have := bound.1; omega)
  refine ⟨rate (mExponent p a z) (Den p a z d),mExponent p a z,rate_pos _ dn,?_⟩
  intro start policy
  obtain ⟨f,k,e,budget,alg,positive,correct⟩ := schedule_program std.output policy
  let A := Quote.Rational.physical f start
  have plan : CorrectPlan (Quote.canonical A) start := by
    intro m n grid lo hi valid
    have eq := Quote.cells m n grid
    obtain ⟨run,i,j,hi',hj',endAt⟩ := correct _ m n (Quote.pack_shape m n grid) lo hi
      (eq.symm.restricted valid)
    simp only [Quote.canonical,A,Quote.Rational.physical,(Quote.pack_shape m n grid).repack]
    refine ⟨⟨eq.feasible run,i,j,hi',hj',?_⟩,eq.feasible run⟩
    rw [←eq i j hi' hj']
    exact endAt
  apply FinalT2.Uniform.detailed dn plan
  intro L quality
  obtain ⟨matched,fast⟩ := Quote.Rational.from_dense start budget positive
  have spec : covers (fun s => (paidAction H Q ds fit hz d L (Quote.Rational.solver f) s).1) := by
    intro F x v k w
    dsimp only
    intro good
    rw [paid_eq,action_eq H Q ds fit hz matched fast]
    exact Together.correct H Q ds fit hz bound quality good
  obtain ⟨g,hg,row⟩ := GamePoly.Execute.rows std.operations ports dec.routine fit
  have prog := OrbitPoly.paid_program H Q ds fit hz (GamePoly.Next.update_ok dec.routine row)
    std.operations ports (GamePoly.Next.update_poly std.operations ports dec.routine a hg)
    alg positive d L
  obtain ⟨E₀⟩ := std.alphabets
  exact quick (first_search E₀ source std.output std.operations std.measure prog spec)

/-- The only use of the polynomial time versus NP separation in this
argument is the SAT test with one generated scheduling matrix. -/
theorem detailed (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ (c : ℝ) (b : ℕ), 0 < c ∧ ∀ start, ExplicitProgram M start → Detailed start c b := by
  rcases alternative std source ports dec ds with fast | failure
  · obtain ⟨d,fit⟩ := denominator_exists 501 100
    obtain ⟨b,red⟩ := Lifting.single std ports dec ds fit fast
    have pos : 0 < d := by have := fit.1; omega
    exact ⟨factor b d,b,factor_pos b pos,
      fun _ alg => simultaneous_failure std.operations source incl sep pos red alg⟩
  · exact failure

theorem simultaneous (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ c : ℝ, 0 < c ∧ ∀ start, ExplicitProgram M start → HardTogether start c := by
  obtain ⟨c,b,h,main⟩ := detailed std source incl sep ports dec ds
  exact ⟨c,h,fun start program => (main start program).together⟩

#print axioms alternative
#print axioms detailed
#print axioms simultaneous
end FinalT2.Results
