import JointStartCostFront
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
open FlowShop.Entropy (phi)
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {e : Law (Clock T)} {W : Weight T}
  (a : Sample (Fin (2^D)) T)

variable (small : a.cfg.β ≤ 1/4) (θ : ℝ) (H : Bins T) {B C : ℝ}

/-- A bound on each selected root, with an affine dependence on the mass
    lost at that root. No conditioning on the later traversal is needed. -/
def RootEstimate (B C : ℝ) :=
  ∀ (n : ℕ) (v : Word), v.length + n = D → Front a n 0 v →
    avg a n v ≤ pot a n v +
      totalJ a.step small θ H (grow a.cfg a.block n a.j v 0) (Law.pt a.start) [] +
      B + C * missing a n v

theorem front_recursion (lab : a.label = index D) (bn : 0 ≤ B) (cn : 0 ≤ C)
    (mid : RootEstimate a small θ H B C)
    (len : w.length + d = D) (front : Front a d k w) :
    avg a d w ≤ Real.log 2 +
      (Forest.choose a.cfg a.block a.j d k w).E
        (fun tr => totalJ a.step small θ H tr (Law.pt a.start) []) +
      B + C * missing a d w := by
  have base (n : ℕ) (v : Word) (len : v.length+n = D) (f : Front a n 0 v) :
      avg a n v ≤ Real.log 2 + (Forest.choose a.cfg a.block a.j n 0 v).E
        (fun tr => totalJ a.step small θ H tr (Law.pt a.start) []) +
        B + C * missing a n v := by
    rw [Forest.choose,Law.ptE]
    exact (mid n v len f).trans
      (add_le_add (add_le_add (add_le_add f.pot_le le_rfl) le_rfl) le_rfl)
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact base _ _ len front
    | succ k =>
      rw [front.avg_cut,Forest.choose,Law.ptE,totalJ,add_zero]
      exact add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) bn)
        (mul_nonneg cn front.missing_nn)
  | succ d ih =>
    cases k with
    | zero => exact base _ _ len front
    | succ k =>
      obtain ⟨hl,hr⟩ := choose_front a lab len front
      have left := ih (w:=w++[false]) (by simp;omega) hl
      have right := ih (w:=w++[true]) (by simp;omega) hr
      rw [avg_step,Forest.choose,fairE,missing_step]
      linarith only [left,right]

theorem charge_bound (lab : a.label = index D) (dep : a.d = D)
    (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t)
    (bn : 0 ≤ B) (cn : 0 ≤ C) (mid : RootEstimate a small θ H B C)
    {δ : ℝ} (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2) :
    (∑ i, Occupancy.charge a i) ≤ Real.log 2 + J a small θ H + B +
      C * (tail a.d (a.j+a.k) + a.d*δ) := by
  rw [charge_avg a lab strict]
  have r := front_recursion a small θ H lab bn cn mid (by simp : ([] : Word).length + D = D)
    (fullFront a lab dep)
  unfold J roots
  conv_rhs => lhs; lhs; rhs; rw [dep]
  exact r.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (missing_bound a lab dp eta) cn))

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.charge_bound
