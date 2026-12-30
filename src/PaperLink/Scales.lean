import PaperLink.FlowUpper
import T2.Gaps

namespace PaperLink.Flow
open SharpFlow FlowShop SharpFlow.Advice.Eliminate
open Wiring.Threshold Closing
open FinalT2
noncomputable section
set_option maxRecDepth 5200
set_option maxHeartbeats 950000

/-- These are the denominators in the actual bounds of the acyclic algorithm. -/
def approximation (s : FinalT1.Shop) : Scale → ℝ
  | .machines => Real.log s.m / Real.log 2
  | .lengths => s.h
  | .variation => Real.log ((s.r : ℝ) + 2) / Real.log 2

variable {P m n b : ℕ} (r : Routes m n P)

def asInput := input r.matrix (r.hn.trans r.n_le) (le_trans (by decide : 1 ≤ 2) r.hn)

theorem same_scale (j : Scale) :
    approximation (asInput r) j = score (shop r) j := by
  cases j with
  | machines => rfl
  | lengths => exact congrArg Nat.cast (height_eq r.matrix (r.hn.trans r.n_le)
      (le_trans (by decide : 1 ≤ 2) r.hn))
  | variation =>
    simp only [approximation,asInput,variation_eq]
    rfl

/-- The upper and lower proofs compare to the same optimum over real starts. -/
theorem same_optimum (T : ℝ) :
    Opt m n r.matrix T ↔ IsLeast {t | Upper.meets (asInput r) t} T := by
  have eq (t : ℝ) : Upper.meets (asInput r) t ↔
      ∃ x, RealTimes.Rectangular r.matrix x m n t :=
    ((asInput r).achievable_iff t).symm.trans (exists_feasible_iff_rectangular r.matrix
      (r.hn.trans r.n_le) (le_trans (by decide : 1 ≤ 2) r.hn) t)
  constructor
  · rintro ⟨a,h⟩
    refine ⟨(eq T).mpr a,?_⟩
    intro t ht
    obtain ⟨y,hy⟩ := (eq t).mp ht
    exact h y t hy
  · rintro ⟨a,h⟩
    exact ⟨(eq T).mp a, fun y t hy => h ((eq t).mpr ⟨y,hy⟩)⟩

/-- All three scales on one and the same matrix have linear growth in P. -/
theorem linear_scales (lo : 4^P ≤ n) (hi : m ≤ 2^(b*P)) (j : Scale) :
    (P:ℝ) / 2 ≤ approximation (asInput r) j ∧
    approximation (asInput r) j * Real.log 2 ≤ ((b:ℝ) + 2) * P := by
  rw [same_scale]
  obtain ⟨h,k⟩ := scales r hi j
  refine ⟨?_,k⟩
  cases j with
  | lengths => exact h
  | variation => exact h
  | machines =>
    have hk : (2:ℝ)^P ≤ (m:ℝ) := by
      exact_mod_cast ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) P).trans (lo.trans r.n_le))
    have l := Real.log_le_log (by positivity) hk
    rw [Real.log_pow] at l
    change (P:ℝ) / 2 ≤ Real.log m / Real.log 2
    exact (half_le_self (Nat.cast_nonneg P)).trans
      ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr l)

end
end PaperLink.Flow
