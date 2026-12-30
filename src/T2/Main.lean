import T2.OrderBound
import T2.GameFinal
import T2.LinearSize
import T2.Paper
import T2.PathMain
import T2.SchedResources
import T2.ScoreBounds
import T2.SlotsMain

namespace FinalT2
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring Wiring.Threshold Wiring.Padding
open FlowShop.Game.Projection.Bundle.Apply Literature
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 11500

/-- Theorem 2, Corollary 2, and the intervening assertion on the
same instances. The approximation constant is chosen before the
scheduler. The same instance works for all three scales. -/
theorem checked {D NP : Class} {M : Native D} {rules : Rules M}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {p : Parameters}
    {E : Work.Provider p} {Q : Work.Build.Tables E}
    (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ (c : ℝ) (b : ℕ), 0 < c ∧ ∀ start, ExplicitProgram M start →
      HardAt start .machines c ∧ HardAt start .lengths c ∧ HardAt start .variation c ∧
      FinalT2.Uniform.Detailed start c b := by
  obtain ⟨c,b,h,all⟩ := ordinal std source incl sep ports dec ds
  exact ⟨c,b,h,fun start program => all start (Comparisons.of_explicit program)⟩

open Closing UniformWork.Quoting

/-- The same-instance lower bound with the restrictions, actual returned
makespan, optimum over real schedules, and all three inequalities visible. -/
theorem paperStatement {D NP : Class} {M : Native D} {rules : Rules M}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {p : Parameters}
    {E : Work.Provider p} {Q : Work.Build.Tables E}
    (std : Conventions rules NP) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) :
    ∃ (c : ℝ) (b : ℕ), 0 < c ∧ ∀ start, Comparisons.Output M start → ∀ B : ℝ,
    ∃ (P m n : ℕ) (p : ℕ → ℕ → ℕ) (C : ℝ) (T : ℕ),
      B < (P:ℝ) ∧ 2 ≤ n ∧ 4^P ≤ n ∧ n ≤ m ∧ m ≤ 2^(b*P) ∧
      (∀ i, i < m → (∃! j, j < n ∧ 1 < p i j) ∧
        ∀ j, j < n → 1 ≤ p i j ∧ p i j ≤ (m^2+1)*m+1) ∧
      height p m n = P+1 ∧ 4^P ≤ SharpFlow.variation p m n ∧ SharpFlow.variation p m n ≤ m ∧
      B < (m:ℝ) ∧ B < (height p m n:ℝ) ∧
      B < Real.log ((SharpFlow.variation p m n:ℝ)+2) / Real.log 2 ∧
      RealTimes.Rectangular p (start (Quote.pack m n p)) m n C ∧
      (∃ i j, i < m ∧ j < n ∧ start (Quote.pack m n p) i j + p i j = C) ∧
      0 < T ∧ (∃ y, RealTimes.Rectangular p y m n T) ∧
      (∀ y t, RealTimes.Rectangular p y m n t → (T:ℝ) ≤ t) ∧
      c * (Real.log m / Real.log 2) * T < C ∧
      c * height p m n * T < C ∧
      c * (Real.log ((SharpFlow.variation p m n:ℝ)+2) / Real.log 2) * T < C := by
  obtain ⟨c,b,h,all⟩ := ordinal std source incl sep ports dec ds
  refine ⟨c,b,h,?_⟩
  intro start output B
  obtain ⟨P,m,n,R,large,jobs,nm,bound,ht,lo,hi,C,T,⟨run,last⟩,pos,⟨opt,best⟩,g⟩ :=
    (all start output).2.2.2 B
  have hm := g .machines
  have hh := g .lengths
  have hr := g .variation
  simp only [score,sizeAt,levels,exceptions] at hh hr
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr pos
  exact ⟨P,m,n,R.matrix,C,T,large,R.hn,jobs,nm,bound,fun i valid =>
    ⟨(R.restricted i valid).1,fun j _ => (R.restricted i valid).2 j⟩,ht,lo,hi,
    hm.1,hh.1,hr.1,run,last,pos,opt,best,(lt_div_iff₀ tp).mp hm.2,
    (lt_div_iff₀ tp).mp hh.2,(lt_div_iff₀ tp).mp hr.2⟩

#print paperStatement
#print axioms paperStatement
#print ordinal
#print axioms ordinal
#print axioms Rank.explicit
#print axioms Order.canonical
#print axioms Comparisons.ordered_iff
#print checked
#print axioms checked
#print axioms Results.theorem2
#print axioms Results.corollary2
#print axioms Results.detailed
#print axioms Results.alternative
#print axioms Lifting.single
#print axioms Lifting.write
#print axioms simultaneous_failure
#print axioms Results.simultaneous
#print axioms GameFinal.lemma2
#print axioms Linear.lemma4
#print axioms Linear.of_formula
#print axioms Linear.small_grid
#print axioms Path.one_sampling_table
#print axioms Path.output_path
#print axioms Bill.actual_table
#print axioms Bill.bits_bound
#print axioms sound_real
#print axioms Flexible.matrix_gap
#print axioms Direct.single
#print axioms Paper.threshold
end FinalT2
