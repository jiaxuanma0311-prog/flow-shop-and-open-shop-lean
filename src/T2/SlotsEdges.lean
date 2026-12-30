import T2.SlotsForest

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Forest
def active (g : Fee) : Fee := fun d j w => g (d+1) j w
def along (g : Fee) : Fee := fun d j w =>
  (g d (j-1) (w++[false])+g d j (w++[true]))/2

def roots (g : Fee) (j : ℕ) : ℕ → ℕ → Word → ℝ
  | d,0,w => g d j w
  | 0,_+1,_ => 0
  | d+1,k+1,w =>
    (roots g j d k (w++[false])+roots g j d (k+1) (w++[true]))/2

theorem sub_flow {g : Fee} (pos : ∀ d j w, 0 ≤ g d j w) (d j : ℕ) (w : Word) :
    sub (active g) d j w ≤ g d j w + sub (along g) d j w := by
  induction d generalizing j w with
  | zero => simp [sub,pos]
  | succ d ih =>
    cases j with
    | zero => simp [sub,pos]
    | succ j =>
      rw [sub,sub,active,along,Nat.add_sub_cancel]
      linarith only [ih j (w++[false]),ih (j+1) (w++[true])]

theorem forest_flow {g : Fee} (pos : ∀ d j w, 0 ≤ g d j w) (j d k : ℕ) (w : Word) :
    forest (active g) j d k w ≤ roots g j d k w + forest (along g) j d k w := by
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact sub_flow pos _ _ _
    | succ k => simp [forest,roots]
  | succ d ih =>
    cases k with
    | zero => exact sub_flow pos _ _ _
    | succ k =>
      rw [forest,forest,roots]
      linarith only [ih k (w++[false]),ih (k+1) (w++[true])]

theorem forest_three {f g u v : Fee} (a b c : ℝ)
    (le : ∀ d j w, f d j w ≤ a*g d j w + b*u d j w + c*v d j w)
    (j d k : ℕ) (w : Word) :
    forest f j d k w ≤ a*forest g j d k w+b*forest u j d k w+c*forest v j d k w := by
  let p : Fee := fun d j w => a*g d j w + b*u d j w
  have hp := forest_linear (f:=p) (g:=g) (h:=u) a b (fun _ _ _ => le_rfl) j d k w
  have ll := forest_linear (f:=f) (g:=p) (h:=v) 1 c (fun d j w => by
    rw [one_mul];exact le _ _ _) j d k w
  linarith only [ll,hp]
#print axioms forest_flow

end
end FinalT2.Path.Slots

