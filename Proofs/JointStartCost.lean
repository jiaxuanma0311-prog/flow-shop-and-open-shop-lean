import JointProfiles
import JointFront
import JointProfilesBounds
import JointPotentialStart
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
open FlowShop.Entropy (phi)
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {e : Law (Clock T)} {W : Weight T}
  (a : Sample (Fin (2^D)) T)

def pot (d : ℕ) (w : Word) := Q (Z a d w) (X a d w)

def avg (d : ℕ) (w : Word) := (uniform d w).E (fun x => pot a 0 x)

theorem avg_zero (w : Word) : avg a 0 w = pot a 0 w := by
  rw [avg,uniform,Law.ptE]

theorem avg_step (d : ℕ) (w : Word) :
    avg a (d+1) w = (avg a d (w++[false]) + avg a d (w++[true]))/2 := by
  rw [avg,uniform,fairE]
  rfl

theorem missing_step (d : ℕ) (w : Word) :
    missing a (d+1) w = (missing a d (w++[false]) + missing a d (w++[true]))/2 := by
  unfold missing
  rw [split_part]
  ring

theorem root_mass (lab : a.label = index D) :
    1 - missing a D [] = a.poll.E size / a.S := by
  rw [missing,sub_sub_cancel,eq_div_iff a.sp.ne',mul_comm,all_part a lab]
  rw [show count (X:=Word) (T:=T) (fun _ => 1) = size from funext count_size]

theorem root_missing (lab : a.label = index D) :
    missing a D [] = Endpoints.budget (retained a) a.d [] := by
  have eq := disintegrate a.sp (p:=a.poll) (d:=a.d) (w:=[])
    (upper_start _ _ _ _ _ _ _) (fun _ _ => 1) (by intro x t; norm_num)
  have c : count (X:=Word) (T:=T) (fun _ => 1) = size := funext count_size
  unfold wt at eq
  rw [c] at eq
  have mass := root_mass a lab
  rw [← eq,mul_div_cancel_left₀ _ a.sp.ne'] at mass
  unfold Endpoints.budget retained
  linarith

theorem missing_bound (lab : a.label = index D) {δ : ℝ}
    (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2) :
    missing a D [] ≤ tail a.d (a.j+a.k) + a.d*δ := by
  rw [root_missing a lab]
  exact lost_fraction a dp eta

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.missing_bound
