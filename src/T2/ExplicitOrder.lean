import T2.RealOutputs
namespace FinalT2.Comparisons
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 500000
variable {D : Class} {M : Native D} {s : Quote.Plan}

theorem of_explicit (gives : ExplicitProgram M s) : Output M s := by
  obtain ⟨g,pg,ok⟩ := gives
  have data := M.compose (M.left (M.left (M.left M.identity))) pg
  have i := M.right (M.left (M.left M.identity))
  have line := M.key data i (M.const .nil)
  have u := M.key line (M.right M.identity) (M.const .nil)
  have v := M.key line (M.right (M.left M.identity)) (M.const .nil)
  refine ⟨_,M.lt (M.mul (M.left u) (M.right v)) (M.mul (M.left v) (M.right u)),?_⟩
  intro a m n h lo hi valid
  obtain ⟨p,q,C,w,e,run⟩ := ok a m n h lo hi valid
  refine ⟨⟨C,run⟩,?_⟩
  intro i j k i₀ j₀ k₀
  simp only [key,W.fst,W.snd,W.num,w,W.ok,decide_eq_true_eq]
  let t := ArrayPlan.table m n p q
  change (ArrayPlan.get t i k).fst.num * (ArrayPlan.get t i j).snd.num <
    (ArrayPlan.get t i j).fst.num * (ArrayPlan.get t i k).snd.num ↔ _
  rw [ArrayPlan.table_get p q i₀ k₀, ArrayPlan.table_get p q i₀ j₀]
  obtain ⟨hk,hk'⟩ := e i k i₀ k₀
  obtain ⟨hj,hj'⟩ := e i j i₀ j₀
  rw [←hk',←hj',div_lt_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hj)]
  change p i k * q i j < p i j * q i k ↔ _
  norm_cast

#print axioms of_explicit
end
end FinalT2.Comparisons
