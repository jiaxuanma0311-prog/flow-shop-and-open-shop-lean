import JointCoarseBound

namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints
open scoped Classical
noncomputable section
variable {T : ℕ}

abbrev Weight (T : ℕ) := Clock T → Trace Word T → ℝ

def GoodWeight (W : Weight T) :=
  (∀ t r, 0 ≤ W t r) ∧ ∀ t r, W t r ≤ 1

def weigh (e : Law (Clock T)) (p : Clock T → Law (Trace Word T))
    (W : Weight T) (f : Clock T → Trace Word T → ℝ) :=
  e.E (fun t => (p t).E (fun r => W t r * f t r))

end
end FlowShop.CurrentPaths.Joint.Survival
