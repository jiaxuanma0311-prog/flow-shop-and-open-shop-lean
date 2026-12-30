import JointStartCostCharge
import JointProfileTest
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
open FlowShop.Entropy (phi)
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {e : Law (Clock T)} {W : Weight T}
  (a : Sample (Fin (2^D)) T)

variable {a}

theorem Front.missing_nn (h : Front a d k w) : 0 ≤ missing a d w := by
  have le := measure a.cfg a.block a.step (fun _ => 1) (fun _ => zero_le_one) d k a.j w a.start
  rw [Law.constE,mul_one] at le
  rw [missing,h _ (fun _ => ⟨zero_le_one,le_rfl⟩),value,weigh,Law.ptE]
  simp only [one_mul]
  exact sub_nonneg.mpr ((div_le_one a.sp).mpr le)

private theorem top_weight : GoodWeight (T:=T) (fun _ _ => 1) :=
  ⟨fun _ _ => zero_le_one,fun _ _ => le_rfl⟩

theorem Front.top_range (h : Front a d 0 w) (t : ℕ) (ht : t ≤ T+1) :
    0 ≤ X a d w t ∧ X a d w t ≤ 1 := by
  have start := start_front a h
  refine ⟨(start.X_range top_weight t ht).1,?_⟩
  rw [start.X_slot,start _ (before_unit _),value]
  let e := Law.pt a.start
  let p := walk a d a.j w 0
  let W : Weight T := fun _ _ => 1
  change a.S * (weigh e p W (fun _ r => r.count (beforeSlot t))/a.S) ≤ 1
  rw [mul_div_cancel₀ _ a.sp.ne']
  apply le_trans _ (weigh_bound e p top_weight (b:=1) (f:=fun _ _ => 1)
    zero_le_one (fun _ _ => le_rfl))
  apply weigh_mono top_weight
  intro u i
  rw [before_count (walk_valid a _ _ _ _ u i)]
  unfold passed
  split_ifs <;> norm_num

theorem Front.pot_le (h : Front a d 0 w) : pot a d w ≤ Real.log 2 := by
  have start := start_front a h
  have mass : ∑ t ∈ range (T+1), Z a d w (atSlot T t) ≤ 1 := by
    refine (slot_le _ (start.Z_nn top_weight)).trans ?_
    rw [start.total_Z]
    exact sub_le_self _ h.missing_nn
  have bound (t) (ht : t ≤ T+1) : 1 ≤ 1+X a d w t ∧ 1+X a d w t ≤ 2 := by
    obtain ⟨l,r⟩ := h.top_range t ht
    constructor <;> linarith
  unfold pot Q
  apply le_trans _ (mul_le_of_le_one_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) mass)
  rw [sum_mul]
  apply sum_le_sum
  intro t ht
  obtain ⟨l,r⟩ := bound t (mem_range.mp ht).le
  obtain ⟨s,p⟩ := bound (t+1) (mem_range.mp ht)
  exact mul_le_mul_of_nonneg_left (FlowShop.Entropy.phi_bounds l s r p).2 (start.Z_nn top_weight _)

theorem Front.avg_cut (h : Front a 0 (k+1) w) : avg a 0 w = 0 := by
  have z (i : Clock T) : Z a 0 w i = 0 := by
    rw [Z,h _ (indicator_unit _)]
    simp [value,weigh,outside,Forest.choose,Forest.traverse,Law.bindE,Tree.run,count]
  rw [avg_zero,pot,Q]
  simp [z]

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.Front.avg_cut
#print axioms FlowShop.CurrentPaths.Joint.Survival.Front.pot_le
#print axioms FlowShop.CurrentPaths.Joint.Survival.Front.missing_nn
