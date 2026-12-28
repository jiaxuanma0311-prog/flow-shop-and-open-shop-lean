import JointBinaryGapBound
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

def cut (h t : ℕ) := if t=0 then 0 else 1+(t-1)*2^h

def binsZ {T : ℕ} (z : Clock T → ℝ) (h : ℕ) (i : Clock T) :=
  ∑ t, ind (group h) i t * z t

def boundary (T h t : ℕ) := min (T+1) (cut h t)

theorem cut_next (h t : ℕ) : cut h (t+1) = 1+t*2^h := by simp [cut]

theorem cut_ge (h t : ℕ) : t ≤ cut h t := by
  cases t with
  | zero => simp [cut]
  | succ t =>
    rw [cut_next]
    have v : t ≤ t * 2^h := Nat.le_mul_of_pos_right _ (by positivity)
    omega

theorem boundary_mono (T h t : ℕ) : boundary T h t ≤ boundary T h (t+1) := by
  unfold boundary
  apply min_le_min_left
  rw [cut_next]
  unfold cut
  split
  · omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

theorem width_le (T h t : ℕ) : boundary T h (t+1) - boundary T h t ≤ 2^h := by
  have h₁ : 1 ≤ 2^h := Nat.one_le_two_pow
  have h₂ : cut h (t+1) ≤ cut h t + 2^h := by
    cases t
    · simp [cut,h₁]
    · rw [cut_next,cut_next,Nat.succ_mul]; omega
  unfold boundary
  omega

end
end FlowShop.CurrentPaths.Joint.Survival
