import JointBinaryGapPair
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

variable {T : ℕ} {S l : ℝ} {z z' z₀ m m' e e' : Clock T → ℝ}
    {x x' x₀ : ℕ → ℝ}

/-- Binary grouping. The child occupancy curves need not vanish at
    the end of the observation interval. -/
theorem binary_gap (hs : 0 ≤ S) (hl : 0 ≤ l)
    (mz : ∀ i, z₀ i = (z i + z' i)/2)
    (mx : ∀ t ≤ T+1, x₀ t = (x t + x' t)/2)
    (h0 : x 0 = 0) (h0' : x' 0 = 0)
    (hx : ∀ t ≤ T+1, 0 ≤ x t ∧ x t ≤ S)
    (hx' : ∀ t ≤ T+1, 0 ≤ x' t ∧ x' t ≤ S)
    (hm : ∀ i, 0 ≤ m i) (hm' : ∀ i, 0 ≤ m' i)
    (dec : ∀ t ≤ T, z (atSlot T t) = m (atSlot T t) + e (atSlot T t) - l*(x (t+1)-x t))
    (dec' : ∀ t ≤ T, z' (atSlot T t) = m' (atSlot T t) + e' (atSlot T t) - l*(x' (t+1)-x' t)) :
    (Q z x + Q z' x')/2 ≤ Q z₀ x₀ + (∑ i, fork (m i) (m' i))/2 +
      ((∑ i, |e i|)+(∑ i, |e' i|))/2 * Real.log (1+S) := by
  let M := fun t => (m (atSlot T t)+m' (atSlot T t))/2
  let X := fun t => 1+x₀ t
  let cm := fun t => twin (m (atSlot T t)) (m' (atSlot T t))
  let ce := fun t => twin (e (atSlot T t)) (e' (atSlot T t))
  let cz := fun t => twin (z (atSlot T t)) (z' (atSlot T t))
  let cx := fun t => twin (1+x t) (1+x' t)
  have box (t) (ht : t ≤ T+1) : 1 ≤ X t ∧ X t ≤ 1+S := by
    rw [show X t = 1+x₀ t from rfl, mx t ht]
    constructor <;> linarith [hx t ht,hx' t ht]
  have core := grouped_potential (n:=T+1) (D:=1+S) cm ce cz cx M X hl
    (by intro i; cases i <;> simp [cx,twin,h0,h0'])
    (by simp [X,mx 0 (Nat.zero_le _),h0,h0'])
    (by intro t ht i; cases i
        · exact le_add_of_nonneg_right (hx' t ht).1
        · exact le_add_of_nonneg_right (hx t ht).1)
    (fun t ht => (box t ht).1)
    (by intro t ht i; cases i
        · exact add_le_add_left (hx' t ht).2 1
        · exact add_le_add_left (hx t ht).2 1)
    (fun t ht => (box t ht).2)
    (by intro t _ i; cases i
        · exact hm' _
        · exact hm _)
    (fun t _ => div_nonneg (add_nonneg (hm _) (hm' _)) (by norm_num))
    (by intro t ht
        unfold cx X
        rw [twin_mean,mx t ht]
        ring)
    (fun _ _ => twin_mean _ _)
    (by intro t ht i
        have le : t ≤ T := Nat.le_of_lt_succ ht
        cases i
        · simp [cz,cm,ce,cx,twin,dec' t le]
        · simp [cz,cm,ce,cx,twin,dec t le])
  have per (t : ℕ) :
      ∑ i, cz t i * (phi (cx t i) (cx (t+1) i) - phi (X t) (X (t+1))) =
        z (atSlot T t) * phi (1+x t) (1+x (t+1)) +
        z' (atSlot T t) * phi (1+x' t) (1+x' (t+1)) -
        2*(z₀ (atSlot T t) * phi (1+x₀ t) (1+x₀ (t+1))) := by
    simp only [Fintype.sum_bool,cz,cx,twin,X,↓reduceIte,Bool.false_eq_true,mz]
    ring
  have other (t : ℕ) : gap (cm t) (M t) + (∑ i, |ce t i|)*Real.log (1+S) =
      fork (m (atSlot T t)) (m' (atSlot T t)) +
      (|e (atSlot T t)| + |e' (atSlot T t)|)*Real.log (1+S) := by
    simp only [cm,M,ce,twin_gap,Fintype.sum_bool]
    rfl
  simp only [per,other,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum] at core
  have mass := slot_le (fun i => fork (m i) (m' i)) (fun i => fork_nn (hm i) (hm' i))
  have err := mul_le_mul_of_nonneg_right
    (add_le_add (slot_le (fun i => |e i|) (fun _ => abs_nonneg _))
      (slot_le (fun i => |e' i|) (fun _ => abs_nonneg _)))
    (Real.log_nonneg (show 1 ≤ 1+S by linarith))
  unfold Q
  linarith only [core,mass,err]

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.binary_gap
