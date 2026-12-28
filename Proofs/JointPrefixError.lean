import JointReplace
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest
noncomputable section
variable {T : ℕ} {c : Config} {w : Word} {d j k : ℕ} {b : ℕ → Bool}
    {u : Test T}

def prior (u : Test T) (H : Bins T) (j : ℕ) : ℕ → ℕ → Word → ℝ
  | d, 0, w => actual u H d j w []
  | 0, _+1, _ => 0
  | d+1, k+1, w => (prior u H j d k (w++[false])+prior u H j d (k+1) (w++[true]))/2

theorem more_err {n : ℕ} {η x y : ℝ} (h : 0 ≤ η) (hxy : 0 ≤ (x+y)/2) :
    (err n η x+err n η y)/2 ≤ err (n+1) η ((x+y)/2) := by
  refine le_trans (le_add_of_nonneg_left ?_) (combine_err h n)
  linarith [mul_nonneg (Nat.cast_nonneg n) h]

theorem prefix_error (step : Word → Clock T → Clock T) (adv : ∀ x t, t ≤ step x t)
    (un : ∀ x t, 0 ≤ u x t) (small : c.β ≤ 1/4) (H : Bins T) (t : Clock T)
    (below : Below u d w (Forest.traverse (Forest.choose c b j d k w) step t) (cap c j)) :
    (Forest.choose c b j d k w).E (fun tr => totalC step small H tr (Law.pt t) []) ≤
      prior u H j d k w + err d c.η (budget u d w) := by
  have zero (n : ℕ) (a : Word) (q : Below u n a (Forest.traverse (Forest.choose c b j n 0 a) step t) (cap c j)) :
      (Forest.choose c b j n 0 a).E (fun tr => totalC step small H tr (Law.pt t) []) ≤
        prior u H j n 0 a + err n c.η (budget u n a) := by
    rw [Forest.choose,Law.ptE,prior]
    exact grouped_error step adv un small H _ _ (seed_below q)
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact zero _ _ below
    | succ k => simp [Forest.choose,prior,totalC,err]
  | succ d ih =>
    cases k with
    | zero => exact zero _ _ below
    | succ k =>
      obtain ⟨hl,hr⟩ := select_below below
      have l := ih hl
      have r := ih hr
      have value : 0 ≤ budget u (d+1) w := by
        have m := below (fun _ _ => 1) (by intros;norm_num)
        have bound := measure c b step (fun _ => 1) (by intro; norm_num) (d+1) (k+1) j w t
        rw [Law.constE,mul_one] at bound
        exact sub_nonneg.mpr (le_of_mul_le_mul_left
          ((m.trans bound).trans_eq (mul_one _).symm) (positive _ _))
      rw [split_budget] at value
      rw [Forest.choose,fairE,prior,split_budget]
      linarith only [l,r,more_err (n:=d) c.nn value]
end
end FlowShop.CurrentPaths.Joint.Endpoints
