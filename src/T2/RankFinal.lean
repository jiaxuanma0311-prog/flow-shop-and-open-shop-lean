import T2.RankClock
import T2.OrderSchedule
namespace FinalT2.Rank
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting Wiring.Threshold Wiring.Threshold.ArrayPlan
set_option maxHeartbeats 720000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7100

variable {D : Class} {M : Native D}


variable {a : Quote.Dense} {m n : ℕ}

theorem execute_ok (h : Quote.Shape m n a) (hm : 0 < m)
    (valid : Restricted (Quote.read a) m n) (ρ : Grid) :
    execute (.pair (encDense a) (intTable m n ρ)) =
      intTable m n (Order.earliest m n (Quote.read a) ρ) := by
  obtain ⟨r,c⟩ := shape h hm
  have hp : Quote.Same m n (cost (encDense a)) (Quote.read a) := by
    intro i j hi hj
    rw [cost,r,at_cell]
    exact min_eq_left ((valid i hi).2 j hj).2
  have hr : Quote.Same m n (decode (intTable m n ρ)) ρ :=
    fun _ _ hi hj => read_int _ hi hj
  simp only [execute,current,ticks,state,rows,njobs,W.fst,W.snd,r,c]
  exact intTable_congr (steps_congr hp hr _)

noncomputable def plan (rank : Quote.Dense → Grid) : Quote.Plan :=
  fun a i j => (Order.earliest a.size (Quote.Rational.columns a)
    (Quote.read a) (rank a) i j : ℝ)

theorem plan_eq (rank : Quote.Dense → Grid) (h : Quote.Shape m n a) (hm : 0 < m) :
    plan rank a = fun i j => (Order.earliest m n (Quote.read a) (rank a) i j : ℝ) := by
  unfold plan
  rw [h.1,←cols,(shape h hm).2]

/-- A rank array can be replaced by an explicit integer schedule using
the same polynomial-time model. Neither the array nor a makespan bound
has to be given as auxiliary input. -/
theorem explicit (ops : CheckOps M) (rank : Quote.Dense → Grid)
    (program : RankProgram M rank)
    (strict : ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
      Restricted (Quote.read a) m n → Order.StrictRows m n (rank a)) :
    ExplicitProgram M (plan rank) := by
  obtain ⟨g,hg,good⟩ := program
  refine ⟨_,M.compose (M.pair M.identity hg) (execute_poly ops),?_⟩
  intro a m n h lo hi valid
  have hm : 0 < m := by omega
  have bd : ∀ i j, i < m → j < n → Quote.read a i j ≤ bound m :=
    fun i j hi hj => ((valid i hi).2 j hj).2
  rw [good a m n h lo hi valid,plan_eq rank h hm]
  refine ⟨Order.earliest m n (Quote.read a) (rank a),fun _ _ => 1,_,
    execute_ok h hm valid (rank a),?_,Order.real_schedule (strict a m n h lo hi valid) bd⟩
  intro i j _ _
  simp

#print axioms execute_ok
#print axioms explicit
end FinalT2.Rank

