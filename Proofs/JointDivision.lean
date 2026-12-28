import JointPart
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {M N : Eval T}
theorem divide (lab : a.label = index D) (len : w.length+(d+1) = D)
    (left : Stable d (w++[false]) M) (rgt : Stable d (w++[true]) N)
    (mz : M (fun _ => 0) = 0) (nz : N (fun _ => 0) = 0)
    (eq : ∀ f, unitTest f → part a (d+1) w f = (M f+N f)/2) :
    FitsAt a d (w++[false]) M ∧ FitsAt a d (w++[true]) N := by
  let test (x : Word) := decide ((2*idx w+1)*2^d ≤ (a.label x).val)
  have which (i : Bool) (u : (uniform d (w++[i])).Ω) (x : Word)
      (lab' : a.label x = a.label ((uniform d (w++[i])).read u)) : test x = i := by
    obtain ⟨l,g⟩ := position (D:=D) d (w++[i]) (by simp;omega) u
    unfold test
    rw [lab',lab]
    rw [idx_append] at l g
    cases i
    · exact decide_eq_false (not_le.mpr (by simpa using g))
    · exact decide_eq_true (by simpa using l)
  have none (i : Bool) : part a d (w++[i]) (fun _ => 0) = 0 := by
    have h : count (T:=T) (X:=Word) (fun _ => 0) = fun _ => 0 := by funext r; simp [count]
    simp [part,atom,h]
  have zero : unitTest (T:=T) (fun _ => 0) := by intro;norm_num
  have aux (b : Bool) (f : TestTick T) (hf : unitTest f) :
      part a d (w++[b]) f = if b then N f else M f := by
    let g : TestTick T := fun z => if test z.x = b then f z else 0
    have hg : unitTest g := by intro z;unfold g;split; exact hf _;norm_num
    let val (i : Bool) := if i = b then f else fun _ => 0
    have ok (i) : unitTest (val i) := by unfold val;split; exact hf; exact zero
    have he (i) (u : (uniform d (w++[i])).Ω) (z : Tick Word T)
        (h : a.label z.x = a.label ((uniform d (w++[i])).read u)) : g z = val i z := by
      unfold g val;rw [which i u z.x h]; split <;> rfl
    have r := eq g hg
    rw [split_part,part_stable a _ _ g _ (he false),part_stable a _ _ g _ (he true),
      left g _ hg (ok false) (fun u z h => he false u z (congrArg a.label h)),
      rgt g _ hg (ok true) (fun u z h => he true u z (congrArg a.label h))] at r
    cases b <;> simp [val,none,mz,nz] at r ⊢ <;> linarith
  exact ⟨aux false,aux true⟩

end
end FlowShop.CurrentPaths.Joint.Survival
