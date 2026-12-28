import JointDisintegrate
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest Records
noncomputable section
variable {T : ℕ} {Y : Type} (a : Sample Y T) {δ : ℝ}
def retained := kernel a.poll a.S a.d []
def readsC (H : Bins T) := prior (retained a) H a.j a.d a.k []

theorem retained_valid : Below (retained a) a.d [] a.poll a.S :=
  fun g gn => (disintegrate a.sp (upper_start _ _ _ _ _ _ _) g gn).le

theorem lost_fraction (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2) :
    budget (retained a) a.d [] ≤ tail a.d (a.j+a.k)+a.d*δ := by
  have eq := disintegrate a.sp (p:=a.poll) (d:=a.d) (w:=[])
    (upper_start _ _ _ _ _ _ _) (fun _ _ => 1) (by intro x t; norm_num)
  have val : count (X:=Word) (T:=T) (fun _ => 1) = size := by
    funext r
    simp [count,size]
  unfold wt at eq
  rw [val] at eq
  have gross_eq : a.poll.E gross = a.S := by
    rw [Sample.poll,Forest.traverse,Law.bindE]
    change (roots a).E _ = _
    have h (tr : Tree a.cfg Word a.S) := (Tree.stats a.step tr a.start).first
    exact (show (roots a).E (fun tr => (Tree.run a.step tr a.start).E gross) =
      (roots a).E (fun _ => a.S) by simp only [h]).trans ((roots a).constE _)
  have bound : a.poll.E lost ≤ a.S*(tail a.d (a.j+a.k)+a.d*δ) := by
    rw [Sample.poll,Forest.traverse,Law.bindE]
    apply le_trans ((roots a).mono (g:=fun tr => a.S*(tr.cutFraction+tr.depth*δ))
      (fun _ => Tree.loss a.step a.adv _ a.start dp eta))
    rw [Law.scale]
    exact mul_le_mul_of_nonneg_left (loss_budget a.block a.cfg _ _ _ _ dp) a.sp.le
  unfold lost at bound
  rw [Law.minus,gross_eq] at bound
  apply le_of_mul_le_mul_left _ a.sp
  rw [budget,retained,mul_sub,mul_one,eq]
  exact bound

/-- All errors in replacing exits by the distribution of surviving
reads. No assumption about independence from ancestor cancellation. -/
theorem removal (small : a.cfg.β ≤ 1/4) (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2)
    (H : Bins T) :
    C a small H ≤ readsC a H + err a.d a.cfg.η (tail a.d (a.j+a.k)+a.d*δ) := by
  apply le_trans (prefix_error a.step a.adv (kernel_nn a.sp) small H a.start (retained_valid a))
  refine add_le_add le_rfl ?_
  unfold err
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (lost_fraction a dp eta)) (by positivity)
end
end FlowShop.CurrentPaths.Joint.Endpoints
