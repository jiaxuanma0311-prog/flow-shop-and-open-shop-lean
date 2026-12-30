import TailParamsAccounting
import TailParamsFinish

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D : Class} {M : Native D}

open ArrayPlan

/-- The output is just an array of nonnegative rational start times.
    Feasibility is required on the stated input promise. The bound C
    here is existential and need not be computed or attained. -/
def ExplicitProgram (M : Native D) (start : Quote.Plan) :=
  ∃ g, M.poly g ∧ ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
    Restricted (Quote.read a) m n →
    ∃ (num den : Grid) (C : ℝ), g (encDense a) = table m n num den ∧
      (∀ i j, i < m → j < n → 0 < den i j ∧ (num i j : ℝ)/den i j = start a i j) ∧
      RealTimes.Rectangular (Quote.read a) (start a) m n C

/-- The cost of the full computation is represented by M.poly.
    The old numerical annotation below counts only serialization.
    It never serves as the runtime of the original scheduling program.
    See ArrayPlan.same_value, same_physical and with_cost. -/
theorem schedule_program (growth : Padding.Growth M) {start : Quote.Plan}
    (algorithm : ExplicitProgram M start) : ScheduleProgram M start := by
  obtain ⟨g,hg,spec⟩ := algorithm
  obtain ⟨alg,B,e,budget⟩ := native growth (calculate_poly hg)
  have correct : ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
      Restricted (Quote.read a) m n →
      let f := measure (calculate g) a
      0 < f.denominator ∧
      Finishes (Quote.read a) (start a) m n ((f.numerator : ℝ)/f.denominator) := by
    intro a m n shape lo hi valid
    obtain ⟨num,den,C,arr,ok,run⟩ := spec a m n shape lo hi valid
    exact computed shape lo hi run arr ok
  exact ⟨_,B,e,budget,alg,fun a m n h u v w => (correct a m n h u v w).1,
    fun a m n h u v w => (correct a m n h u v w).2⟩

def Explicit (M : Native D) :=
  ∃ c : ℝ, 0 < c ∧ ∀ start, ExplicitProgram M start →
    HardAt start .machines c ∧ HardAt start .lengths c ∧ HardAt start .variation c

theorem explicit_of_manuscript (growth : Padding.Growth M) (paper : Manuscript M) :
    Explicit M := by
  obtain ⟨c,pos,bad⟩ := paper
  exact ⟨c,pos,fun start alg => bad start (schedule_program growth alg)⟩

#print axioms schedule_program
#print axioms explicit_of_manuscript
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
