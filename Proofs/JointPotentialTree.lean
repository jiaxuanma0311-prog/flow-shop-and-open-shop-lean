import JointPotentialFork
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {r : ℕ} {q θ : ℝ} {v : Word}
theorem potential_tree (lab : a.label = index D) (strict : Strict a)
    (hq : 0 < q) (r : ℕ) (small : a.cfg.β ≤ 1/4) (tp : 0 ≤ θ) (tu : θ ≤ 1)
    (len : w.length+d = D) (hj : remaining a.j v = j)
    (hw : GoodWeight W) (fit : Inside a d j w m e W) :
    avg a d w ≤ pot a d w +
      totalJ a.step small θ (scale a r) (grow a.cfg a.block d j w m) e v +
      toll a q r d w := by
  induction d generalizing j w v m e W with
  | zero =>
    rw [avg_zero]
    cases j <;> simp [grow,totalJ,toll,extra]
  | succ d ih =>
    have l1 : (w++[false]).length + d = D := by simp;omega
    have l2 : (w++[true]).length + d = D := by simp;omega
    cases j with
    | zero =>
      obtain ⟨left,rgt⟩ := suffix a lab len hw fit
      have x := ih l1 hj hw left
      have y := ih l2 hj hw rgt
      simp only [grow,totalJ] at x y ⊢
      have z := propagate a x y (leaf_gain strict hq r hw fit left rgt)
      simpa only [add_zero,zero_div] using z
    | succ j =>
      obtain ⟨U,V,hu,hv,left,rgt⟩ := walk_children a lab len small hw fit
      have f : remaining a.j (false::v) = j := by simp [remaining] at hj ⊢; omega
      have g : remaining a.j (true::v) = j+1 := by simpa [remaining] using hj
      have z := propagate a (ih l1 f hu left) (ih l2 g hv rgt)
        (fork_gain strict hq r small tp tu hw hu hv fit left rgt)
      rw [grow,totalJ]
      have eq : scale a r v = group (exponent a.cfg (j+1)-r) := by rw [scale,hj]
      rw [eq]
      exact z

end
end FlowShop.CurrentPaths.Joint.Survival
