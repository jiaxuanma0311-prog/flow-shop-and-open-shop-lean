import JointPotentialTree
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {r : ℕ} {q θ : ℝ}
theorem extra_mono {η g H x : ℝ} (np : 0 ≤ η) (qp : 0 < q) (gp : 0 ≤ g)
    (hp : 0 ≤ H) (xp : 0 ≤ x) (le : d ≤ D) :
    extra η q g H d x ≤ extra η q g H D x := by
  have n : (d:ℝ) ≤ D := by exact_mod_cast le
  unfold extra
  gcongr

theorem potential_root (lab : a.label = index D) (dep : a.d = D)
    (strict : Strict a) (hq : 0 < q) (r : ℕ) (small : a.cfg.β ≤ 1/4)
    (tp : 0 ≤ θ) (tu : θ ≤ 1) {δ : ℝ} (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2) :
    (∑ i, Occupancy.charge a i) ≤ Real.log 2 + J a small θ (scale a r) +
      extra a.cfg.η q (price a r) (Real.log (1+a.S)) a.d (tail a.d (a.j+a.k)+a.d*δ) := by
  let B := extra a.cfg.η q (price a r) (Real.log (1+a.S)) a.d 0
  let C := (a.d:ℝ) * Real.log (1+a.S) * (1+2*q)
  have hp := Real.log_nonneg (le_add_of_nonneg_right a.sp.le)
  have gp := price_nn a r
  have np := a.cfg.nn
  have bn : 0 ≤ B := by unfold B extra; positivity
  have cn : 0 ≤ C := by unfold C; positivity
  have ident (x : ℝ) : extra a.cfg.η q (price a r) (Real.log (1+a.S)) a.d x = B + C*x := by
    unfold B C extra
    ring
  have root : RootEstimate a small θ (scale a r) B C := by
    intro n v len f
    have yes : GoodWeight (T:=T) (fun _ _ => 1) :=
      ⟨fun _ _ => zero_le_one,fun _ _ => le_rfl⟩
    have est := potential_tree lab strict hq r small tp tu len
      (v:=[]) (by simp [remaining]) yes (start_front a f)
    have increase := extra_mono np hq gp hp f.missing_nn (by omega : n ≤ a.d)
    rw [ident] at increase
    exact est.trans ((add_le_add le_rfl increase).trans_eq (add_assoc _ _ _).symm)
  rw [ident,←add_assoc]
  exact charge_bound a small θ (scale a r) lab dep strict bn cn root dp eta

end
end FlowShop.CurrentPaths.Joint.Survival
