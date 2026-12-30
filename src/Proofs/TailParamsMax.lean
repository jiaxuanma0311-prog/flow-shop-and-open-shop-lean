import TailParamsArray

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D : Class} {M : Native D}

namespace ArrayPlan

/-- Cross multiplication uses no division or precision bound. -/
def compare (u v : W) := decide (u.fst.num * v.snd.num ≤ v.fst.num * u.snd.num)

def winners (x : W) :=
  seq (x.list.filter fun v => decide ((x.list.filter fun u => !(compare u v)).length = 0))

def best (x : W) := row (winners x) 0

theorem best_poly (M : Native D) : M.poly best := by
  have u := M.right M.identity
  have v := M.right (M.left M.identity)
  have cmp := M.le (M.mul (M.left u) (M.right v)) (M.mul (M.left v) (M.right u))
  have fails := M.keep (M.left M.identity) (M.neg cmp)
  have found := M.keep M.identity (M.eq (M.len fails) (M.const (.nat 0)))
  have top := M.key found (M.const (.nat 0)) (M.const .nil)
  unfold best
  simpa only [row,winners,compare,W.fst,W.snd,W.ok,list_seq,W.nat.injEq,W.num] using top

theorem compare_ok {u v : W} (p : 0 < u.snd.num) (q : 0 < v.snd.num) :
    compare u v = true ↔ val u ≤ val v := by
  rw [compare,decide_eq_true_eq,val,val,div_le_div_iff₀ (Nat.cast_pos.mpr p) (Nat.cast_pos.mpr q)]
  rw [←Nat.cast_mul,←Nat.cast_mul,Nat.cast_le]

theorem winners_ok (x v : W) (pos : ∀ u ∈ x.list, 0 < u.snd.num) :
    v ∈ (winners x).list ↔ v ∈ x.list ∧ ∀ u ∈ x.list, val u ≤ val v := by
  simp only [winners,list_seq,List.mem_filter,decide_eq_true_eq,List.length_eq_zero_iff,
    List.filter_eq_nil_iff,Bool.not_eq_true',Bool.not_eq_false]
  apply and_congr_right
  intro hv
  exact forall_congr' fun u => forall_congr' fun hu => compare_ok (pos u hu) (pos v hv)

theorem maximum (x : W) (ne : x.list ≠ []) (pos : ∀ u ∈ x.list, 0 < u.snd.num) :
    best x ∈ x.list ∧ ∀ u ∈ x.list, val u ≤ val (best x) := by
  classical
  have nonempty : x.list.toFinset.Nonempty := by
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨w,List.mem_toFinset.mpr hw⟩
  obtain ⟨v,hv,h⟩ := Finset.exists_max_image x.list.toFinset val nonempty
  have win : v ∈ (winners x).list := (winners_ok x v pos).mpr
    ⟨List.mem_toFinset.mp hv,fun _ hu => h _ (List.mem_toFinset.mpr hu)⟩
  apply (winners_ok x (best x) pos).mp
  unfold best row
  cases eq : (winners x).list with
  | nil => simp [eq] at win
  | cons a xs => exact List.mem_cons_self

end ArrayPlan
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
