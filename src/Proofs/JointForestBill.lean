import JointCoarseSplit
import JointThree
import JointRank
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {Y : Type} {T r d j m k : ℕ} {w v : Word} {e : Law (Clock T)}
    {L : ℝ} {V : Clock T → ℝ} (a : Sample Y T)

def plan (r : ℕ) : Bins T := fun v => slower a.cfg r (remaining a.j v)
def fore (V : Clock T → ℝ) (d k : ℕ) (w : Word) :=
  (Forest.choose a.cfg a.block a.j d k w).E (fun tr => bill V a.step tr (Law.pt a.start))

theorem fore_bound {δ M : ℝ} (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2)
    (lo : ∀ t, 0 ≤ V t) (hi : ∀ t, V t ≤ M) :
    fore a V a.d a.k [] ≤ tail a.d (a.j+a.k)+a.d*δ+M/a.S := by
  have pt (tr : Tree a.cfg Word a.S) :
      bill V a.step tr (Law.pt a.start) ≤ tr.cutFraction+tr.depth*δ+M/a.S := by
    rw [bill,Law.ptE]
    apply (div_le_iff₀ a.sp).mpr
    have upper := (Tree.run a.step tr a.start).mono (f:=pay V a.start)
      (g:=fun u => u.lost + M) (fun i => (min_le_right _ _).trans (add_le_add le_rfl
        ((sub_le_self _ (lo _)).trans (hi _))))
    rw [Law.plus,Law.constE] at upper
    apply upper.trans
    rw [add_mul,div_mul_cancel₀ _ a.sp.ne',mul_comm _ a.S]
    exact add_le_add (Tree.loss a.step a.adv tr a.start dp eta) le_rfl
  unfold fore
  apply le_trans ((roots a).mono (g:=fun tr => tr.cutFraction+tr.depth*δ+M/a.S) (fun _ => pt _))
  rw [Law.plus,Law.constE]
  exact add_le_add (loss_budget a.block a.cfg _ _ _ _ dp) le_rfl

theorem mix {A B C p x y b l n u v z : ℝ} (d : ℕ)
    (lft : A ≤ x + 2*d*(l+u+z)) (rgt : B ≤ y + 2*d*(n+v+z))
    (step : p ≤ C - (x+y)/2 + 2*((l+n)/2+b+z)) (pr : (u+v)/2 ≤ b) :
    p + (A+B)/2 ≤ C + 2*((d+1:ℕ):ℝ)*((l+n)/2+b+z) := by
  push_cast
  linarith only [lft,rgt,step,mul_le_mul_of_nonneg_left pr (Nat.cast_nonneg (α:=ℝ) d)]

theorem selected_bound {u : Test T} (mono : Monotone V)
    (below : Below u d w (Forest.traverse (Forest.choose a.cfg a.block a.j d k w)
      a.step a.start) a.S) :
    0 ≤ Endpoints.budget u d w ∧ 0 ≤ fore a V d k w := by
  have b := below (fun _ _ => 1) (by intros;norm_num)
  have bound := measure a.cfg a.block a.step (fun _ => 1) (by intro; norm_num) d k a.j w a.start
  rw [Law.constE,mul_one] at bound
  refine ⟨sub_nonneg.mpr (le_of_mul_le_mul_left
    ((b.trans bound).trans_eq (mul_one _).symm) a.sp),?_⟩
  exact sum_nonneg fun i _ => mul_nonneg ((Forest.choose a.cfg a.block a.j d k w).nn i)
    (nn V a.step mono a.adv _ _)

end
end FlowShop.CurrentPaths.Joint.Cross
