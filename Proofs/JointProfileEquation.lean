import JointNoise
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {q b l : ℝ}
theorem bins_contract (h : ℕ) (z : Clock T → ℝ) :
    ∑ i, |binsZ z h i| ≤ ∑ i, |z i| := by
  apply le_trans (sum_le_sum (s:=univ) (fun i _ =>
    abs_sum_le_sum_abs (fun j => ind (group h) i j * z j) univ))
  rw [sum_comm]
  simp [ind,apply_ite abs]

theorem bins_law (h : ℕ) (e : Law (Clock T)) (i : Clock T) :
    binsZ (law e id) h i = law e (group h) i := by
  unfold binsZ law
  simp only [← Law.scale,Law.interchange]
  simp [ind]
  rfl

theorem Inside.equation (fit : Inside a d j w m e W)
    (rel : b = l * (a.S / Forest.cap a.cfg j)) (h : ℕ) (t : ℕ) (ht : t ≤ T) :
    let p := walk a d j w m
    binsZ (Z a d w) h (atSlot T t) = blend e p b (group h) (atSlot T t) +
      binsZ (noise a d w e p W b) h (atSlot T t) -
      l*(X a d w (boundary T h (t+1))-X a d w (boundary T h t)) := by
  intro p
  let y := fun i => (a.S/Forest.cap a.cfg j)*jumps e p W i
  have flow := binsZ_diff (x:=X a d w) (z:=y) h (fun t ht => (fit.X_delta t ht).symm) t ht
  have bl : blend e p b (group h) (atSlot T t) = binsZ (blend e p b id) h (atSlot T t) := by
    conv => lhs; unfold blend; rw [←bins_law,←bins_law]
    simp only [binsZ,blend,mul_add,mul_sub,mul_left_comm b, mul_sum,sum_add_distrib,sum_sub_distrib]
  rw [←flow,bl]
  unfold binsZ
  rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold noise y
  rw [rel]
  ring

end
end FlowShop.CurrentPaths.Joint.Survival
