import TailParamsSelect

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop FlowShop.Compression FlowShop.Whole Closing Closing.FromSAT Traversal
open FlowShop.Game.Projection.Bundle.Apply
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork SharpFlow.Tests.Ports.Numbered
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5200

/-- An output schedule with makespan C. The second conjunct rules out
    a loose upper bound on its completion times. -/
def Finishes (p : Grid) (start : ℕ → ℕ → ℝ) (m n : ℕ) (C : ℝ) :=
  RealTimes.Rectangular p start m n C ∧
  ∃ i j, i < m ∧ j < n ∧ start i j + p i j = C

/-- Polynomial on explicitly encoded matrices, with the claimed
    objective attained by the returned schedule on the promise.
    No behavior on matrices outside the promise is required here. -/
def ScheduleProgram {D : Class} (M : Native D) (start : Quote.Plan) : Prop :=
  ∃ (f : Quote.Dense → Quote.Rational.Answer) (C e : ℕ),
    Quote.Rational.OutputBound f C e ∧ RationalProgram M f ∧ Positive f ∧
    ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m → Restricted (Quote.read a) m n →
      Finishes (Quote.read a) (start a) m n ((f a).numerator / (f a).denominator : ℝ)

/-- A counterexample measured against the actual makespan of a finite
    array schedule. The optimum is over schedules with real starts. -/
def HardAt (start : Quote.Plan) (j : Scale) (c : ℝ) :=
  ∀ B : ℝ, ∃ s : Shop, 2 ≤ s.n ∧ s.n ≤ s.m ∧
    (∀ i, i < s.m → (∃! k, k < s.n ∧ 1 < s.p i k) ∧
      ∀ k, k < s.n → 1 ≤ s.p i k ∧ s.p i k ≤ (s.m^2 + 1)*s.m + 1) ∧
    B < sizeAt s j ∧ ∃ (C : ℝ) (T : ℕ),
    Finishes s.p (start (Quote.pack s.m s.n s.p)) s.m s.n C ∧
    0 < T ∧ Opt s.m s.n s.p T ∧ c * score s j < C / T

def Manuscript {D : Class} (M : Native D) :=
  ∃ c : ℝ, 0 < c ∧ ∀ start, ScheduleProgram M start →
    HardAt start .machines c ∧ HardAt start .lengths c ∧ HardAt start .variation c

theorem manuscript_of_tails {D : Class} {M : Native D} (tails : UniformTails M) :
    Manuscript M := by
  obtain ⟨c,pos,all⟩ := tails
  refine ⟨c,pos,?_⟩
  rintro start ⟨f,k,e,budget,alg,positive,correct⟩
  have finished : ∀ m n p, 2 ≤ n → n ≤ m → Restricted p m n →
      Finishes p (start (Quote.pack m n p)) m n ((Quote.Rational.physical f start).time m n p) := by
    intro m n p lo hi valid
    have h := Quote.cells m n p
    obtain ⟨run,i,j,hi',hj',eq⟩ := correct _ m n (Quote.pack_shape m n p) lo hi
      (h.symm.restricted valid)
    refine ⟨h.feasible run,i,j,hi',hj',?_⟩
    rw [←h i j hi' hj']
    exact eq
  have good : Admissible M f start :=
    ⟨⟨k,e,budget⟩,alg,positive,fun m n p lo hi valid => (finished m n p lo hi valid).1⟩
  have each : ∀ j, HardAt start j c := by
    intro j B
    obtain ⟨s,lo,hi,valid,large,_,T,hT,opt,gap⟩ := all f start good j B
    exact ⟨s,lo,hi,valid,large,_,T,finished _ _ _ lo hi valid,hT,opt,gap⟩
  exact ⟨each _,each _,each _⟩

theorem manuscript {D : Class} (M : Native D) (p : Parameters)
    (bad : ∀ {a z d : ℕ}, p.Fits a → 1024*a ≤ z → Fits 501 100 d →
      ∀ {f : Quote.Dense → Quote.Rational.Answer} {C e : ℕ} (start : Quote.Plan),
      Quote.Rational.OutputBound f C e → RationalProgram M f → Positive f →
      Feasible (Quote.Rational.physical f start) →
      ∀ j N, Violation (Quote.Rational.physical f start) j N (1/(Den p a z d:ℝ))) :
    Manuscript M :=
  manuscript_of_tails (uniform_tails M p bad)

#print axioms manuscript
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
