import JointFront
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

theorem walk_children (lab : a.label = index D) (len : w.length+(d+1) = D)
    (small : a.cfg.β ≤ 1/4) (hw : GoodWeight W)
    (h : Inside a (d+1) (j+1) w m e W) :
    let p := walk a d j (w++[false]) (m+1)
    ∃ U V : Weight T, GoodWeight U ∧ GoodWeight V ∧
      Inside a d j (w++[false]) (m+1) e U ∧
      Inside a d (j+1) (w++[true]) (m+1) (right a.cfg small e p) V := by
  intro p
  let q := walk a d (j+1) (w++[true]) (m+1)
  obtain ⟨U,V,hu,hv,split⟩ := children a.cfg small p q e (a.block m) W hw
  refine ⟨U,V,hu,hv,?_⟩
  apply divide a lab len (val_stable hu _ (covered a)) (val_stable hv _ (covered a))
    vzero vzero
  intro f hf
  have partEq := split (fun _ r => count f r) (fun _ => count_add f)
    (by intros;simp [count,Trace.erase])
  rw [h f hf]
  let l := Forest.cap a.cfg j
  let b := 1+2*a.cfg.β
  have pl : 0 < l := positive _ _
  have pb : 0 < b := by have := a.cfg.lo; unfold b; positivity
  let F := fun (_ : Clock T) (r : Trace Word T) => count f r
  change weigh e (fun t => correct a.cfg (a.block m) t (branch a.cfg t (p t) q)) W F/(b*l) =
    (weigh e p U F/l + weigh (right a.cfg small e p) q V F/(b*l))/2
  rw [partEq]
  dsimp only [F]
  change (b * _ + _)/2/(b*l) = _
  field_simp
  ring

end
end FlowShop.CurrentPaths.Joint.Survival
