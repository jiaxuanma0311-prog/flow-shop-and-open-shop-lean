import JointInherit
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {p : Clock T → Law (Trace Word T)}

theorem tick_test (i : Clock T) : unitTest (fun z => ind id i z.b) := by
  intro z
  dsimp only [ind]
  split <;> norm_num

theorem Inside.total_Z (h : Inside a d j w m e W) :
    ∑ i, Z a d w i = 1 - missing a d w := by
  have hit (i : Clock T) := h _ (tick_test i)
  have all := h (fun _ => 1) (by intro;norm_num)
  simp only [Z,hit,missing,sub_sub_cancel,all,value,weigh,←sum_div,Law.interchange,
    ←mul_sum, Trace.interchange]
  simp [ind]

theorem Inside.applied (h : Inside a d j w m e W) (f : Clock T → ℝ) :
    ∑ i, f i * Z a d w i =
      weigh e (walk a d j w m) W (fun _ => tally f)/Forest.cap a.cfg j := by
  have hit (i : Clock T) := h _ (tick_test i)
  simp only [Z,hit,value,weigh,←mul_div_assoc,←sum_div, ←Law.scale,Law.interchange,
    mul_left_comm (f _) (W _ _),←mul_sum]
  have l (i) (r : Trace Word T) :
      f i * count (fun z => ind id i z.b) r =
        count (fun z => f i * ind id i z.b) r := by
    unfold count
    induction r.book with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
  simp only [l,Trace.interchange]
  simp [ind,tally]

theorem Inside.le_test (h : Inside a d j w m e W) (hw : GoodWeight W)
    (f : Clock T → ℝ) (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1) :
    ∑ i, f i * Z a d w i ≤
      (∑ i, f i * law (finish e (walk a d j w m)) id i) + d*(2*a.cfg.η) := by
  let tr := grow a.cfg a.block d j w m
  let p := walk a d j w m
  rw [h.applied,end_eq,test_eq]
  apply (div_le_iff₀ (positive _ _)).mpr
  rw [mul_comm,←Law.constE e ((d:ℝ) * (2*a.cfg.η)),←Law.plus,←Law.scale]
  apply Law.mono
  intro i
  have x : (p (e.read i)).E (fun r => W (e.read i) r * tally f r) ≤
      (p (e.read i)).E (tally f) := Law.mono _ (fun _ =>
      mul_le_of_le_one_left (count_nn _ (fun j => f0 j.b)) (hw.2 _ _))
  refine x.trans ((read_test a.step f f0 f1 tr _).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (growth a.block a.cfg d j w m).1)
      (by have := a.cfg.nn; positivity))) (positive _ _).le

end
end FlowShop.CurrentPaths.Joint.Survival
