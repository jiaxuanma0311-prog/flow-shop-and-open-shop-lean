import JointFork
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Records Forest
noncomputable section
variable {T : ℕ} {X Z : Type} {s θ : ℝ} {c : Config}
variable (step : X → Clock T → Clock T) (small : c.β ≤ 1/4)

include small in
def totalJ (θ : ℝ) (H : Bins T) : {s : ℝ} → Tree c X s → Law (Clock T) → List Bool → ℝ
  | _, .leaf _, _, _ => 0
  | _, .cut _, _, _ => 0
  | _, .node _ _ l r, e, w =>
    mixJ c θ e (Tree.run step l) (Tree.run step r) (H w) +
    (totalJ θ H l e (false::w) +
      totalJ θ H r (right c small e (Tree.run step l)) (true::w))/2

theorem treeJ (tp : 0 < θ) (th : θ ≤ 1/4) (H F : Bins T)
    (refineH : ∀ w, Coarsens (H w) (F w))
    (tr : Tree c X s) (e : Law (Clock T)) (w : List Bool) :
    totalJ step small θ H tr e w ≤
      θ*totalC step small F tr e w +
        8*(c.β^2/θ)*(totalX step small H tr e w + 6*c.η*tr.depth) := by
  induction tr generalizing e w with
  | leaf | cut =>
    rw [totalJ,totalC,Tree.depth,Nat.cast_zero,mul_zero,mul_zero,add_zero,zero_add]
    exact mul_nonneg (by positivity) (total_bounds step small _ _ _ _).1
  | @node l s h flag a b ha hb =>
    let p := Tree.run step a
    let q := Tree.run step b
    let y := right c small e p
    have lft := ha e (false::w)
    have rgt := hb y (true::w)
    have localStep : mixJ c θ e p q (H w) ≤
        θ*dist (F w) (finish e p) (finish y q) +
        8*(c.β^2/θ)*(Xat step (.node h flag a b) e (H w) + 6*c.η) := by
      simp only [Xat,Tree.run]
      exact (mix_bound_at c small tp th e p q (H w) flag).trans
        (add_le_add (mul_le_mul_of_nonneg_left (dist_mono (refineH w) _ _) tp.le) le_rfl)
    rw [totalJ,totalC,totalX,Tree.depth,Nat.cast_add,Nat.cast_one]
    have a' : (a.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_left _ _
    have b' : (b.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_right _ _
    have err := mul_le_mul_of_nonneg_left (add_le_add a' b')
      (mul_nonneg (show 0 ≤ c.β^2/θ by positivity) c.nn)
    dsimp only [y,p,q] at *
    linarith only [lft,rgt,localStep,err]

def J (a : Sample Z T) (h : a.cfg.β ≤ 1/4) (θ : ℝ) (H : Bins T) :=
  (roots a).E (fun tr => totalJ a.step h θ H tr (Law.pt a.start) [])
theorem avg_info (a : Sample Z T) (h : a.cfg.β ≤ 1/4) (tp : 0 < θ) (th : θ ≤ 1/4)
    (H F : Bins T) (refineH : ∀ w, Coarsens (H w) (F w)) :
    J a h θ H ≤ θ*C a h F + 8*(a.cfg.β^2/θ)*(Y a h H + 6*a.cfg.η*a.d) := by
  unfold J C Y
  refine le_trans ((roots a).mono (g:=fun tr =>
      θ*totalC a.step h F tr (Law.pt a.start) [] +
      8*(a.cfg.β^2/θ)*(totalX a.step h H tr (Law.pt a.start) [] + 6*a.cfg.η*tr.depth))
      (fun _ => treeJ a.step h tp th H F refineH _ _ _)) ?_
  simp only [Law.plus,Law.scale]
  have dep : (roots a).E (fun tr => (tr.depth:ℝ)) ≤ a.d := depth_bound _ _ _ _ _ _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left dep (mul_nonneg (by norm_num) a.cfg.nn))) (by positivity))
end
end FlowShop.CurrentPaths.Joint.Endpoints
