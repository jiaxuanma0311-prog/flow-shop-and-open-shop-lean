import T2.Dominance
import T2.OrderReal
import T2.RankBase

namespace FinalT2.Comparisons
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 600000
variable {D : Class} {M : Native D} {s : Quote.Plan}

def earlier (s : Quote.Plan) : Quote.Plan :=
  fun a i j => (Order.earliest a.size (Quote.Rational.columns a)
    (Quote.read a) (position s a) i j : ℝ)

theorem compare_schedule (h : Output M s) :
    Rank.RankProgram M (position s) ∧
    (∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m → Restricted (Quote.read a) m n →
      Order.StrictRows m n (position s a)) ∧ Dominates (earlier s) s := by
  refine ⟨write h,?_,?_⟩
  · obtain ⟨cmp,_,spec⟩ := h
    intro a m n shape lo hi valid
    obtain ⟨_,run⟩ := (spec _ _ _ shape lo hi valid).1
    exact (ranks shape valid run).1
  · obtain ⟨cmp,_,spec⟩ := h
    intro a m n shape lo hi valid
    obtain ⟨c,run⟩ := (spec _ _ _ shape lo hi valid).1
    refine ⟨⟨c,run⟩,?_⟩
    intro i j u v
    have cols_eq : Quote.Rational.columns a = n :=
      (cols a).symm.trans (width_eq shape (by omega))
    rw [earlier,shape.1,cols_eq]
    exact Order.dominates run (ranks shape valid run).2 i j u v

/-- A polynomial procedure returning the order of the jobs on every machine
also gives a comparator. The comparison need only be correct on actual cells. -/
def OrderedBy (M : Native D) (s : Quote.Plan) :=
  ∃ rank, Rank.RankProgram M rank ∧ ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
    Restricted (Quote.read a) m n →
      (∃ C, RealTimes.Rectangular (Quote.read a) (s a) m n C) ∧
      Order.StrictRows m n (rank a) ∧ Order.Respects m n (Quote.read a) (rank a) (s a)

theorem ordered_iff : OrderedBy M s ↔ Output M s := by
  constructor
  · rintro ⟨rank,⟨g,pg,ok⟩,spec⟩
    have data := M.compose (M.left (M.left (M.left M.identity))) pg
    have a := M.right (M.left (M.left M.identity))
    have row := M.key data a (M.const .nil)
    have get := M.left (M.key row (M.right M.identity) (M.const .nil))
    have get' := M.left (M.key row (M.right (M.left M.identity)) (M.const .nil))
    refine ⟨_,M.lt get get',?_⟩
    intro a m n shape lo hi valid
    obtain ⟨run,distinct,respects⟩ := spec _ _ _ shape lo hi valid
    refine ⟨run,?_⟩
    intro i j k u v w
    simp only [key,W.fst,W.snd,W.num,ok _ _ _ shape lo hi valid,W.ok,decide_eq_true_eq]
    change Rank.decode (Rank.intTable m n (rank a)) i k <
      Rank.decode (Rank.intTable m n (rank a)) i j ↔ _
    rw [Rank.read_int _ u w,Rank.read_int _ u v]
    have step := (Order.respects_iff run.choose_spec
      (fun i j hi hj => ((valid i hi).2 j hj).1)).mp respects
    refine ⟨step _ _ _ u w v,fun e => ?_⟩
    rcases lt_trichotomy (rank a i k) (rank a i j) with less|eq|more
    · exact less
    · have := distinct i k j u w v eq
      subst k
      exact (lt_irrefl _ e).elim
    · exact (e.asymm (step i j k u v w more)).elim
  · intro h
    obtain ⟨rank,rows,_⟩ := compare_schedule h
    refine ⟨_,rank,?_⟩
    intro a m n shape lo hi valid
    obtain ⟨cmp,_,spec⟩ := h
    obtain ⟨c,run⟩ := (spec _ _ _ shape lo hi valid).1
    exact ⟨⟨c,run⟩,rows _ _ _ shape lo hi valid,(ranks shape valid run).2⟩

#print axioms compare_schedule
#print axioms ordered_iff
end
end FinalT2.Comparisons
