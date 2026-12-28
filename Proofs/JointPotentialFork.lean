import JointPotentialMix
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {r : ℕ} {q θ : ℝ} {U V : Weight T}
theorem fork_gain (strict : Strict a) (hq : 0 < q) (r : ℕ)
    (small : a.cfg.β ≤ 1/4) (tp : 0 ≤ θ) (tu : θ ≤ 1)
    (hw : GoodWeight W) (hu : GoodWeight U) (hv : GoodWeight V)
    (fit : Inside a (d+1) (j+1) w m e W)
    (left : Inside a d j (w++[false]) (m+1) e U)
    (rgt : Inside a d (j+1) (w++[true]) (m+1)
      (right a.cfg small e (walk a d j (w++[false]) (m+1))) V) :
    (pot a d (w++[false])+pot a d (w++[true]))/2 ≤
      pot a (d+1) w +
        mixJ a.cfg θ e (walk a d j (w++[false]) (m+1))
          (walk a d (j+1) (w++[true]) (m+1)) (group (exponent a.cfg (j+1)-r))
      + oneT a q r (d+1) w := by
  let l := (1-θ)*Forest.cap a.cfg j/a.S
  have bs := a.cfg.lo
  have sp := a.sp
  have cp := positive a.cfg j
  have nn := sub_nonneg.mpr tu
  have lp : 0 ≤ l := by unfold l; positivity
  have h1 : 1-θ = l*(a.S/Forest.cap a.cfg j) := by unfold l; field_simp
  have h2 : (1-θ)*(1/(1+2*a.cfg.β)) = l*(a.S/Forest.cap a.cfg (j+1)) := by
    unfold l
    rw [cap]
    field_simp
    ring
  have up : (1-θ)*(1/(1+2*a.cfg.β)) ≤ 1 := by
    rw [←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have p := combine strict hq lp hw hu hv fit left rgt h1 h2 nn (sub_le_self _ tp)
    (by positivity) up (exp_cost_next a.cfg small j r) (exp_cost a.cfg small j r)
    (exp_cost_next a.cfg small j r)
  rw [fee_mix] at p
  exact p

end
end FlowShop.CurrentPaths.Joint.Survival
