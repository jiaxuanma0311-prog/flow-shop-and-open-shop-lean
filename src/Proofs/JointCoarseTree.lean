import JointForestBill
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {Y : Type} {T r d j m k : ℕ} {w v : Word} {e : Law (Clock T)}
    {L : ℝ} {V : Clock T → ℝ} (a : Sample Y T)

variable (mono : Monotone V) (lp : 0 < L) (small : a.cfg.β ≤ 1/4)
    (hit : ∀ j ≤ a.j, 2^(exponent a.cfg j + r) < T →
        Detect V (slower a.cfg r j) (Forest.cap a.cfg j * L))
include mono lp small hit
theorem layer (hj : remaining a.j v = j+1)
    (below : Below (retained a) (d+1) w
      (emit a.step (grow a.cfg a.block (d+1) (j+1) w m) e) (Forest.cap a.cfg (j+1))) :
    info a d w (plan a r v) ≤
      ent a (d+1) w - (ent a d (w++[false])+ent a d (w++[true]))/2 +
      2*(Endpoints.budget (retained a) (d+1) w +
        bill V a.step (grow a.cfg a.block (d+1) (j+1) w m) e+2/L) := by
  rw [←info_ent,plan,hj]
  by_cases active : 2^(exponent a.cfg (j+1) + r) < T
  · have lim : j+1 ≤ a.j := by unfold remaining at hj;omega
    apply le_add_of_nonneg_of_le (info_nn a d w (group T))
    exact (info_le _ _ _ _).trans (by
      linarith only [compare a.adv mono (hit _ lim active) lp small below])
  rw [slower,group_large (le_of_not_gt active)]
  have bn := nonnegative _ _ _ _ _ _ a.adv below
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg bn (nn V a.step mono a.adv _ _)) (by positivity)))

theorem tree (hj : remaining a.j v = j)
    (below : Below (retained a) d w (emit a.step (grow a.cfg a.block d j w m) e) (Forest.cap a.cfg j)) :
    forks a (plan a r) d j w v ≤ ent a d w +
      2*d*(Endpoints.budget (retained a) d w + bill V a.step (grow a.cfg a.block d j w m) e+2/L) := by
  induction d generalizing j w v m e with
  | zero => simpa [forks] using ent_nn a 0 w
  | succ d ih =>
    cases j with
    | zero =>
      have bn := nonnegative _ _ _ _ _ _ a.adv below
      rw [forks]
      exact add_nonneg (ent_nn _ _ _) (mul_nonneg (by positivity) (add_nonneg
        (add_nonneg bn (nn V a.step mono a.adv _ _)) (by positivity)))
    | succ j =>
      obtain ⟨hl,hr⟩ := next_below small below
      have f : remaining a.j (false::v) = j := by simp [remaining] at hj ⊢; omega
      have g : remaining a.j (true::v) = j+1 := by simpa [remaining] using hj
      have st := layer a mono lp small hit hj below
      rw [split_budget,grow] at st
      rw [forks,split_budget,grow]
      exact mix d (ih f hl) (ih g hr) st (add_bill V a.step small _ _ _ _ _)

end
end FlowShop.CurrentPaths.Joint.Cross
