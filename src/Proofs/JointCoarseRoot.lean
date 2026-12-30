import JointCoarseTree
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {Y : Type} {T r d j m k : ℕ} {w v : Word} {e : Law (Clock T)}
    {L : ℝ} {V : Clock T → ℝ} (a : Sample Y T)

theorem start (mono : Monotone V) (lp : 0 < L) (small : a.cfg.β ≤ 1/4)
    (hit : ∀ j ≤ a.j, 2^(exponent a.cfg j + r) < T →
        Detect V (slower a.cfg r j) (Forest.cap a.cfg j * L))
    (below : Below (retained a) d w (Forest.traverse (Forest.choose a.cfg a.block a.j d k w)
      a.step a.start) a.S) :
    startInfo a (plan a r) a.j d k w ≤ 3 +
      2*d*(Endpoints.budget (retained a) d w + fore a V d k w + 2/L) := by
  have zero (i : ℕ) (x : Word) (b : Below (retained a) i x
      (Forest.traverse (Forest.choose a.cfg a.block a.j i 0 x) a.step a.start) a.S) :
      startInfo a (plan a r) a.j i 0 x ≤ 3 +
        2*i*(Endpoints.budget (retained a) i x + fore a V i 0 x + 2/L) := by
    rw [startInfo,fore,Forest.choose,Law.ptE]
    exact (tree a mono lp small hit (v:=[]) (by simp [remaining]) (seed_below b)).trans
      (add_le_add (ent_le a i x) le_rfl)
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact zero _ _ below
    | succ k => norm_num [startInfo]
  | succ d ih =>
    cases k with
    | zero => exact zero _ _ below
    | succ k =>
      obtain ⟨b,f⟩ := selected_bound a mono below
      obtain ⟨l,g⟩ := select_below below
      have pn : 0 ≤ 2/L := by positivity
      rw [split_budget] at b
      rw [fore,Forest.choose,fairE] at f
      rw [startInfo,split_budget,fore,Forest.choose,fairE]
      have hl := ih l
      have hr := ih g
      unfold fore at hl hr
      push_cast
      linarith only [hl,hr,b,f,pn]

theorem reads {δ : ℝ} (r : ℕ) (lp : 0 < L) (small : a.cfg.β ≤ 1/4)
    (dp : 0 < δ) (eta : a.cfg.η ≤ δ^2/2) :
    readsJ a (plan a r) ≤ 3 + 2*a.d*((tail a.d (a.j+a.k)+a.d*δ) +
       (tail a.d (a.j+a.k)+a.d*δ + (a.j+1:ℝ)*6*T*L/(2:ℝ)^r/a.S)+2/L) := by
  obtain ⟨V,mono,lo,hi,hit⟩ := clock_potential a r L lp
  exact (start a mono lp small hit (retained_valid a)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (lost_fraction a dp eta)
      (fore_bound a dp eta lo hi)) le_rfl) (by positivity)))

end
end FlowShop.CurrentPaths.Joint.Cross
