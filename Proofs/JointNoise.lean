import JointProfileLoss
import JointProfilesFlow
import JointOscBins
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {p : Clock T → Law (Trace Word T)} {q b : ℝ}
def blend (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (b : ℝ)
    (g : Bin T) (i : Clock T) :=
  law (finish e p) g i + b*(law e g i - law (finish e p) g i)
def noise (a : Sample (Fin (2^D)) T) (d : ℕ) (w : Word)
    (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (W : Weight T)
    (b : ℝ) (i : Clock T) := Z a d w i - blend e p b id i + b*jumps e p W i

def allowance (a : Sample (Fin (2^D)) T) (d : ℕ) (w : Word) (q : ℝ) :=
  2*(d*(2*a.cfg.η)) + missing a d w + 2*(q*missing a d w + 1/q)

theorem blend_nn (hb : 0 ≤ b) (hb' : b ≤ 1) (e : Law (Clock T))
    (p : Clock T → Law (Trace Word T)) (g : Bin T) (i : Clock T) :
    0 ≤ blend e p b g i := by
  unfold blend
  linarith only [mul_nonneg hb (law_nn e g i),mul_nonneg (sub_nonneg.mpr hb') (law_nn (finish e p) g i)]

theorem Inside.noise_bound (h : Inside a d j w m e W) (hw : GoodWeight W)
    (hq : 0 < q) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∑ i, |noise a d w e (walk a d j w m) W b i| ≤ allowance a d w q := by
  let p := walk a d j w m
  let R := law (finish e p) id
  let E := law e id
  have v (i : Clock T) :
      |noise a d w e p W b i| ≤ |Z a d w i - R i| + |jumps e p W i - (E i-R i)| := by
    rw [show noise a d w e p W b i =
      (Z a d w i-R i) + b*(jumps e p W i - (E i-R i)) by unfold noise R E blend;ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hb]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hb')
  apply (sum_le_sum (s:=univ) (fun i _ => v i)).trans
  rw [sum_add_distrib]
  exact add_le_add (h.exit_error hw) ((jumps_error hw e p).trans
    (mul_le_mul_of_nonneg_left (h.weight_loss hw hq) (by norm_num)))

end
end FlowShop.CurrentPaths.Joint.Survival
