import JointGreedy
import Grouping
namespace FlowShop.CurrentPaths.Joint
open Finset Real Records Records.Sample Table Trace
noncomputable section
variable {J T : ℕ}
namespace Occupancy
def localTick (a : Sample (Fin J) T) (x : Fin J) (j : ℕ) (e : Tick Forest.Word T) : ℝ :=
  if a.label e.x = x then occ j e else 0
def u (a : Sample (Fin J) T) (x : Fin J) (j : ℕ) :=
  (J:ℝ) * a.poll.E (Trace.count (localTick a x j))
theorem nonneg (a : Sample (Fin J) T) (x : Fin J) (j : ℕ) : 0 ≤ u a x j := by
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ =>
    mul_nonneg (a.poll.nn i) (count_nn _ ?_))
  intro e
  unfold localTick occ cover
  split_ifs <;> norm_num

theorem project (a : Sample (Fin J) T) (j : ℕ) :
    ∑ x, u a x j = (J:ℝ) * a.poll.E (fun y => cover a.start y.out j) := by
  unfold u
  rw [← mul_sum,Law.interchange]
  simp only [Trace.interchange]
  have eq (e : Tick Forest.Word T) : ∑ x, localTick a x j e = occ j e := by
    simp [localTick]
  simp only [eq]
  congr 1
  apply le_antisymm
  · apply Law.mono
    intro i
    exact ((Forest.valid a.adv _ _ i).occupancy j).le
  · apply Law.mono
    intro i
    exact ((Forest.valid a.adv _ _ i).occupancy j).ge

theorem sum_compare {Y : Type} (l : List Y) (f g : Y → ℝ) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem i hx))

/-- The predecessor slot of every finite successful read lies in
its own surviving interval, on the same sample. -/
theorem dominates (a : Sample (Fin J) T)
    (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t)
    (z : Cell J T) (fin : z.2.val < T+1) :
    (J:ℝ)*a.S*a.F z ≤ u a z.1 (z.2.val-1) := by
  have nz : z.2 ≠ Fin.last (T+1) := fun e => by rw [e] at fin; exact lt_irrefl _ fin
  simp only [F,if_neg nz,add_zero,raw,u,mul_assoc,mul_div_cancel₀ _ a.sp.ne']
  refine mul_le_mul_of_nonneg_left (a.poll.mono ?_) (Nat.cast_nonneg _)
  intro i
  have valid : Valid a.step a.start (a.poll.read i) :=
    Forest.valid a.adv _ _ i
  apply sum_compare
  intro e he
  unfold hits localTick occ cover
  split
  · next h =>
    have b := (valid.tick e he).2.1
    have c : e.a.val < e.b.val := by
      rw [b]
      exact strict e.x e.a (by rwa [← b,h.2])
    rw [h.2] at c
    rw [if_pos h.1,if_pos (by rw [h.2];omega)]
  · split_ifs <;> norm_num
end Occupancy
end
end FlowShop.CurrentPaths.Joint

