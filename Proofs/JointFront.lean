import JointProfiles
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

theorem covered : Covers (walk a d j w m) (Forest.cap a.cfg j) d w :=
  fun f hf => grow_measure a.cfg a.block a.step f hf _ _ _ _

theorem suffix (lab : a.label = index D) (len : w.length+(d+1) = D)
    (hw : GoodWeight W) (h : Inside a (d+1) 0 w m e W) :
    Inside a d 0 (w++[false]) m e W ∧ Inside a d 0 (w++[true]) m e W := by
  apply divide a lab len (val_stable hw _ (covered a)) (val_stable hw _ (covered a))
    vzero vzero
  intro f hf
  rw [h f hf]
  simp only [value,weigh,walk,grow,Tree.run,Law.mapE,cap,div_one]
  simp only [uniform,fairE]
  simp only [Law.E,← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]

def outside (d k : ℕ) (w : Word) :=
  fun t => Forest.traverse (Forest.choose a.cfg a.block a.j d k w) a.step t
def Front (d k : ℕ) (w : Word) :=
  FitsAt a d w (value (Law.pt a.start) (outside a d k w) (fun _ _ => 1) a.S)
theorem fullFront (lab : a.label = index D) (dep : a.d = D) : Front a D a.k [] := by
  intro f _
  rw [value,weigh,Law.ptE]
  simp only [one_mul]
  rw [eq_div_iff a.sp.ne',mul_comm,all_part a lab]
  unfold Sample.poll
  rw [dep];rfl

theorem choose_front (lab : a.label = index D) (len : w.length+(d+1) = D)
    (h : Front a (d+1) (k+1) w) :
    Front a d k (w++[false]) ∧ Front a d (k+1) (w++[true]) := by
  have one : GoodWeight (T:=T) (fun _ _ => 1) := ⟨fun _ _ => zero_le_one,fun _ _ => le_rfl⟩
  have cv (d k : ℕ) (w : Word) : Covers (outside a d k w) a.S d w :=
    fun f hn t => measure _ _ _ _ hn d k _ w t
  apply divide a lab len (val_stable one _ (cv _ _ _)) (val_stable one _ (cv _ _ _))
    vzero vzero
  intro f hf
  rw [h f hf]
  simp only [value,weigh,Law.ptE,outside,Forest.traverse,Forest.choose,Law.bindE,fairE]
  ring

theorem start_front (h : Front a d 0 w) : Inside a d a.j w 0 (Law.pt a.start) (fun _ _ => 1) := by
  intro f hf
  rw [h f hf]
  simp only [value,weigh,Law.ptE,outside,Forest.traverse,Forest.choose,Law.bindE]
  rfl

end
end FlowShop.CurrentPaths.Joint.Survival
