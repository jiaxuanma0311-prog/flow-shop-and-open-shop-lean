import JointOnly
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

def atSlot (T t : ℕ) : Clock T := ⟨t%(T+2),Nat.mod_lt _ (by omega)⟩

def Q {T : ℕ} (z : Clock T → ℝ) (x : ℕ → ℝ) :=
  ∑ t ∈ range (T+1), z (atSlot T t) * phi (1+x t) (1+x (t+1))

@[simp] theorem atSlot_val {T t : ℕ} (h : t ≤ T+1) : (atSlot T t).val = t :=
  Nat.mod_eq_of_lt (by omega)

end
end FlowShop.CurrentPaths.Joint.Survival
