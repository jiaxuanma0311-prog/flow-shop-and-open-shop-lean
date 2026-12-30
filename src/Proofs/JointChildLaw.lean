import JointSeparate
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest
noncomputable section
variable {T : ℕ} {c : Config} {s l : ℝ}
    {d j k a : ℕ} {w : Word} {b : ℕ → Bool} {u : Test T}
    {step : Word → Clock T → Clock T} {e : Law (Clock T)}

theorem emit_children (small : c.β ≤ 1/4) (rel : (1+2*c.β)*l = s)
    (p : Tree c Word l) (q : Tree c Word s) (flag : Bool)
    (f : Test T) (fn : ∀ x t, 0 ≤ f x t) :
    wt (emit step (.node rel flag p q) e) f ≤
      ((s/l)*wt (emit step p e) f + wt (emit step q (right c small e (Tree.run step p))) f)/2 := by
  simp only [wt,emit,Tree.run,Law.bindE,right_E]
  let val := count (X:=Word) (T:=T) (fun i => f i.x i.b)
  let x := Tree.run step p
  let y := Tree.run step q
  have le : e.E (fun t => (correct c flag t (branch c t (x t) y)).E val) ≤
      e.E (fun t => (branch c t (x t) y).E val) :=
    e.mono (fun _ => count_correct _ _ _ _ (fun i => fn i.x i.b))
  apply le.trans
  rw [show s/l = 1+2*c.β from (div_eq_iff p.positive.ne').mpr rel.symm]
  unfold rightIn after
  simp only [branch,Law.forkE,additive _ _ val (count_add _),rightIn,after,Law.plus,Law.scale]
  unfold val x y
  exact le_of_eq (by ring)

theorem next_below (small : c.β ≤ 1/4)
    (h : Below u (d+1) w (emit step (grow c b (d+1) (j+1) w a) e) (cap c (j+1))) :
    let p := grow c b d j (w++[false]) (a+1)
    let q := grow c b d (j+1) (w++[true]) (a+1)
    Below u d (w++[false]) (emit step p e) (cap c j) ∧
    Below u d (w++[true]) (emit step q (right c small e (Tree.run step p))) (cap c (j+1)) := by
  rw [grow] at h
  exact split_below h (positive _ _) (positive _ _)
    (upper_grow _ _ _ _ _ _ _) (upper_grow _ _ _ _ _ _ _) (emit_children small rfl _ _ _)

theorem select_below {t : Clock T}
    (h : Below u (d+1) w (Forest.traverse (Forest.choose c b j (d+1) (k+1) w) step t) (cap c j)) :
    Below u d (w++[false]) (Forest.traverse (Forest.choose c b j d k (w++[false])) step t) (cap c j) ∧
    Below u d (w++[true]) (Forest.traverse (Forest.choose c b j d (k+1) (w++[true])) step t) (cap c j) := by
  refine split_below h (positive _ _) (positive _ _)
    (upper_start _ _ _ _ _ _ _) (upper_start _ _ _ _ _ _ _) ?_
  intro f _
  simp only [wt,Forest.traverse,Forest.choose,Law.bindE,fairE,div_self (positive c j).ne',one_mul]
  all_goals exact le_rfl

theorem seed_below {t : Clock T}
    (h : Below u d w (Forest.traverse (Forest.choose c b j d 0 w) step t) (cap c j)) :
    Below u d w (emit step (grow c b d j w 0) (Law.pt t)) (cap c j) := by
  intro g gn
  have r := h g gn
  rw [Forest.traverse,Forest.choose,Law.bindE,Law.ptE] at r
  rw [emit,Law.bindE,Law.ptE]
  exact r
end
end FlowShop.CurrentPaths.Joint.Endpoints
