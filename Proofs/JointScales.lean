import JointBins
import JointLoss
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace
noncomputable section
variable {T : ℕ} {X : Type} {s : ℝ} {c : Config}
abbrev Bins (T : ℕ) := List Bool → Bin T
variable (step : X → Clock T → Clock T) (small : c.β ≤ 1/4)
def Xat (step : X → Clock T → Clock T) (tr : Tree c X s) (e : Law (Clock T)) (h : Bin T) :=
  dist h e (finish e (Tree.run step tr))

include small in
def totalX (H : Bins T) : {s : ℝ} → Tree c X s → Law (Clock T) → List Bool → ℝ
  | _, .leaf p, e, w => Xat step (.leaf p : Tree c X 1) e (H w)
  | _, .cut h, e, w => Xat step (.cut h : Tree c X _) e (H w)
  | _, .node h flag l r, e, w =>
    Xat step (.node h flag l r) e (H w) +
    (totalX H l e (false::w) +
     totalX H r (right c small e (Tree.run step l)) (true::w))/2

include small in
def totalC (H : Bins T) : {s : ℝ} → Tree c X s → Law (Clock T) → List Bool → ℝ
  | _, .leaf _, _, _ => 0
  | _, .cut _, _, _ => 0
  | _, .node _ _ l r, e, w =>
    let y := right c small e (Tree.run step l)
    dist (H w) (finish e (Tree.run step l)) (finish y (Tree.run step r)) +
    (totalC H l e (false::w) + totalC H r y (true::w))/2

theorem total_bounds (H : Bins T) (tr : Tree c X s) (e : Law (Clock T)) (w : List Bool) :
    0 ≤ totalX step small H tr e w ∧
    totalX step small H tr e w ≤ 2*(tr.depth+1:ℝ) ∧
    0 ≤ totalC step small H tr e w := by
  induction tr generalizing e w with
  | leaf =>
    rw [totalX,totalC,Tree.depth]
    rw [Nat.cast_zero,zero_add,mul_one]
    exact ⟨dist_nn _ _ _,dist_le _ _ _,le_rfl⟩
  | cut =>
    rw [totalX,totalC,Tree.depth]
    rw [Nat.cast_zero,zero_add,mul_one]
    exact ⟨dist_nn _ _ _,dist_le _ _ _,le_rfl⟩
  | @node l s h flag a b ha hb =>
    let u := right c small e (Tree.run step a)
    obtain ⟨v₁,v₂,v₃⟩ := ha e (false::w)
    obtain ⟨z₁,z₂,z₃⟩ := hb u (true::w)
    rw [totalX,totalC,Tree.depth]
    refine ⟨add_nonneg (dist_nn _ _ _) (div_nonneg (add_nonneg v₁ z₁) (by norm_num)),?_,
      add_nonneg (dist_nn _ _ _) (div_nonneg (add_nonneg v₃ z₃) (by norm_num))⟩
    have hi : Xat step (.node h flag a b) e (H w) ≤ 2 := dist_le _ _ _
    have a' : (a.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_left _ _
    have b' : (b.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_right _ _
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem recur (H Q F : Bins T)
    (refineChild : ∀ v i, Coarsens (H (i::v)) (Q v))
    (final : ∀ v, Coarsens (Q v) (F v))
    (tr : Tree c X s) (e : Law (Clock T)) (w : List Bool) :
    totalX step small H tr e w ≤ Xat step tr e (H w) +
      (1-c.β/4)*totalX step small Q tr e w +
      3*totalC step small F tr e w + 6*c.η*tr.depth := by
  have positive : 0 ≤ 1-c.β/4 := by linarith
  induction tr generalizing e w with
  | leaf | cut =>
    rw [totalX,totalX,totalC,Tree.depth,Nat.cast_zero,mul_zero,mul_zero,add_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg positive (dist_nn _ _ _))
  | @node l s h flag a b ha hb =>
    let p := Tree.run step a
    let q := Tree.run step b
    let y := right c small e p
    have lft := ha e (false::w)
    have rgt := hb y (true::w)
    have localStep :
        (Xat step a e (H (false::w)) + Xat step b y (H (true::w)))/2 ≤
        (1-c.β/4)*Xat step (.node h flag a b) e (Q w) +
        3*dist (F w) (finish e p) (finish y q) + 6*c.η := by
      simp only [Xat,Tree.run]
      have pre := div_le_div_of_nonneg_right
        (add_le_add (dist_mono (refineChild w false) e (finish e p))
          (dist_mono (refineChild w true) y (finish y q))) (by norm_num : (0:ℝ) ≤ 2)
      refine pre.trans ((fork_bound c small e p q (Q w) flag).trans ?_)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (dist_mono (final w) _ _) (by norm_num))) le_rfl
    rw [totalX,totalX,totalC,Tree.depth,Nat.cast_add,Nat.cast_one]
    have a' : (a.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_left _ _
    have b' : (b.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_right _ _
    have err := mul_le_mul_of_nonneg_left (add_le_add a' b') c.nn
    dsimp only [y,p,q] at *
    linarith only [lft,rgt,localStep,err]
end
end FlowShop.CurrentPaths.Joint.Endpoints

