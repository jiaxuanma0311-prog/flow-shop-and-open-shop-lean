import JointOsc
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

variable {T : ℕ} {x : ℕ → ℝ} {z : Clock T → ℝ}

theorem slot_fiber (h t : ℕ) (ht : t ≤ T) (i : Clock T) :
    group h i = atSlot T t ↔ i.val ∈ Ico (boundary T h t) (boundary T h (t+1)) := by
  have p : 0 < 2^h := by positivity
  have cap : i.val < T + 2 := i.isLt
  rw [Fin.ext_iff,atSlot_val (by omega),mem_Ico]
  unfold group boundary
  split
  · rename_i e
    cases t with
    | zero => simp [cut]
    | succ t =>
      rw [cut_next,cut_next]
      omega
  · rename_i e
    simp only
    cases t with
    | zero =>
      rw [cut_next,Nat.zero_mul]
      exact iff_of_false (Nat.succ_ne_zero _) (fun a =>
        e (Or.inl (Nat.lt_one_iff.mp (a.2.trans_le (min_le_right _ _)))))
    | succ t =>
      rw [cut_next,cut_next]
      have lo := Nat.le_div_iff_mul_le (x:=t) (y:=i.val-1) p
      have hi := Nat.div_lt_iff_lt_mul (x:=i.val-1) (y:=t+1) p
      omega

theorem binsZ_interval (z : Clock T → ℝ) (h t : ℕ) (ht : t ≤ T) :
    binsZ z h (atSlot T t) =
      ∑ i ∈ Ico (boundary T h t) (boundary T h (t+1)), z (atSlot T i) := by
  have eq : binsZ z h (atSlot T t) =
      ∑ i ∈ univ.filter (fun i => group h i = atSlot T t), z i := by
    simp [binsZ,ind,sum_filter]
  rw [eq]
  apply sum_bij (fun i _ => i.val)
  · intro i hi
    exact (slot_fiber h t ht i).mp (mem_filter.mp hi).2
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    have cap : i ≤ T+1 := (mem_Ico.mp hi).2.le.trans (min_le_left _ _)
    refine ⟨atSlot T i,mem_filter.mpr ⟨mem_univ _,(slot_fiber h t ht _).mpr ?_⟩,
      atSlot_val cap⟩
    rwa [atSlot_val cap]
  · intro i _
    exact congrArg z (Fin.ext (atSlot_val (T:=T) (t:=i.val) (by omega))).symm

theorem binsZ_diff (h : ℕ)
    (diff : ∀ t ≤ T, z (atSlot T t) = x (t+1) - x t) (t : ℕ) (ht : t ≤ T) :
    binsZ z h (atSlot T t) = x (boundary T h (t+1)) - x (boundary T h t) := by
  rw [binsZ_interval z h t ht,← sum_Ico_sub x (boundary_mono T h t)]
  apply sum_congr rfl
  intro i hi
  exact diff i (Nat.le_of_lt_succ ((mem_Ico.mp hi).2.trans_le (min_le_left _ _)))

theorem sum_blocks (T h : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ range (T+1), ∑ i ∈ Ico (boundary T h t) (boundary T h (t+1)), f i)
      = ∑ i ∈ range (T+1), f i := by
  let U := fun t => ∑ i ∈ range (boundary T h t), f i
  have per (t) : (∑ i ∈ Ico (boundary T h t) (boundary T h (t+1)), f i) =
      U (t+1)-U t := sum_Ico_eq_sub f (boundary_mono _ _ _)
  simp only [per,sum_range_sub]
  have top : boundary T h (T+1) = T+1 := min_eq_left (cut_ge h _)
  simp [U,top,show boundary T h 0 = 0 by simp [boundary,cut]]

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.binsZ_diff
