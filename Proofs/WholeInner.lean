import WholeSlots

namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop} {t : Op s → ℕ} {q : Frame} {f : Op s → ℕ}
variable (h : (build s).Certificate t)
    (cap : ∀ i c, usage (short t q) v f i c ≤ step s)
    {o u : Op s} (mem : o ∈ pool t q) {i j : ℕ} (hi : i ∈ (v o).machines)
include h cap mem hi

theorem inner_cap (fc : ∀ o ∈ short t q, f o < A s) :
    queue t q f i o + (v o).duration ≤ cost s q := by
  have small : slot f i o ≤ 2*A s-1 := by
    rw [slot]
    split
    · have a := fc o (mem_filter.mpr ⟨mem,by assumption⟩)
      have b := Nat.mod_lt i (bounds s).2.2.1
      omega
    · exact Nat.zero_le _
  apply (finishes h cap mem hi).trans
  have a := Nat.mul_le_mul_right (step s) small
  have b := Nat.succ_mul (slot f i o-1) (step s)
  by_cases z : slot f i o = 0
  · simp [lag,len,z,cost]
  rw [show (slot f i o-1).succ = slot f i o by omega] at b
  rw [lag,len,if_neg z,if_neg z,cost]
  omega

theorem inner_before (lt : slot f i o < slot f j u) :
    queue t q f i o + (v o).duration ≤ queue t q f j u :=
  (finishes h cap mem hi).trans ((lag_lt s q lt).trans (Nat.le_add_right _ _))

theorem inner_route (lt : i < j) (hj : j ∈ (v o).machines) :
    queue t q f i o + (v o).duration ≤ queue t q f j o := by
  have a := (mem_support.mp hi).2.2
  have b := (mem_support.mp hj).2.2
  have g := same_group (a.trans b.symm)
  have mi := Nat.mod_add_div i (A s)
  have mj := Nat.mod_add_div j (A s)
  rw [g] at mi
  have sh : (v o).Short := ((v o).time hi).trans ((constant_duration hi hj).2 lt.ne)
  apply inner_before h cap mem hi
  simp only [slot,if_pos sh]
  omega

theorem inner_mutex (mu : u ∈ pool t q) (hu : i ∈ (v u).machines)
    (ne : (v o).job ≠ (v u).job) :
    queue t q f i o + (v o).duration ≤ queue t q f i u ∨
    queue t q f i u + (v u).duration ≤ queue t q f i o := by
  rcases lt_trichotomy (slot f i o) (slot f i u) with lt|eq|gt
  · exact Or.inl (inner_before h cap mem hi lt)
  · have a := front_ne mem mu (r:=fun x => (v x).job) (wt f i (slot f i u)) ne
    rw [show wt f i (slot f i u) o = (v o).duration by
          rw [wt,if_pos eq,atMachine,if_pos hi,(v o).time hi],
        show wt f i (slot f i u) u = (v u).duration by
          rw [wt,if_pos rfl,atMachine,if_pos hu,(v u).time hu]] at a
    rw [queue,queue,eq,add_assoc,add_assoc]
    exact a.imp (Nat.add_le_add_left · _) (Nat.add_le_add_left · _)
  · exact Or.inr (inner_before h cap mu hu gt)


end
end FlowShop.Whole

