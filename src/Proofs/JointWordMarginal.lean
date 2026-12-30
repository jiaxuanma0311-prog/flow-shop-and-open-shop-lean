import JointRemoval
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest Records
noncomputable section
variable {T : ℕ} {Y : Type} [DecidableEq Y] (a : Sample Y T)

def output (x : Word) (t : Clock T) :=
  retained a x t + if t = Fin.last (T+1) then 1 - ∑ v, retained a x v else 0

omit [DecidableEq Y] in
theorem output_total (x : Word) : ∑ t, output a x t = 1 := by
  simp [output,sum_add_distrib]

omit [DecidableEq Y] in
theorem output_pos (x : Word) (t : Clock T) : 0 ≤ output a x t := by
  have sp := a.sp
  have nn (v) : 0 ≤ retained a x v := kernel_nn sp x v
  refine add_nonneg (nn t) ?_
  split
  · apply sub_nonneg.mpr
    unfold retained kernel
    rw [← sum_div]
    have h := measure a.cfg a.block a.step (fun w => if w = x then 1 else 0)
      (by intro i; dsimp only; split <;> norm_num) a.d a.k a.j [] a.start
    have z : ∑ v, wt a.poll (select x v) ≤ a.S * prob (uniform a.d []) x := by
      rw [← wt_sum]
      have eq : (fun y i => ∑ v, select (T:=T) x v y i) =
          (fun y _ => if y = x then 1 else 0) := by
        funext y i
        by_cases e : y = x <;> simp [select,e]
      rw [eq]
      exact h
    rcases (pos_prob (uniform a.d []) x).eq_or_lt with e|e
    · rw [←e,mul_zero,div_zero]; norm_num
    exact (div_le_one (mul_pos sp e)).mpr z
  exact le_rfl

theorem raw_joint (y : Y) (t : Clock T) :
    (uniform a.d []).E (fun x => if a.label x = y then retained a x t else 0) = a.raw y t := by
  let g : Test T := fun x v => if a.label x = y ∧ v = t then 1 else 0
  have h := disintegrate (w:=[]) (d:=a.d) (p:=a.poll) a.sp (upper_start _ _ _ _ _ _ _)
    g (by intro x v;unfold g;split <;> norm_num)
  have eq (x) : (∑ v, g x v * retained a x v) =
      if a.label x = y then retained a x t else 0 := by
    by_cases e : a.label x = y <;> simp [g,e]
  rw [Sample.raw,eq_div_iff a.sp.ne',mul_comm]
  unfold gain at h
  change a.S * (uniform a.d []).E (fun x => ∑ v, g x v * retained a x v) = _ at h
  simp only [eq] at h
  exact h

/-- The same leaf-time kernel used in the substitution of exits,
pushed through the position labelling, gives the actual joint law F. -/
theorem output_joint (y : Y) (t : Clock T) :
    (uniform a.d []).E (fun x => if a.label x = y then output a x t else 0) = a.F (y,t) := by
  by_cases ht : t = Fin.last (T+1)
  · subst t
    have eq (x : Word) :
        (if a.label x = y then output a x (Fin.last (T+1)) else 0) =
        (if a.label x = y then retained a x (Fin.last (T+1)) else 0) +
        ((if a.label x = y then (1:ℝ) else 0) -
          ∑ v, if a.label x = y then retained a x v else 0) := by
      by_cases e : a.label x = y <;> simp [output,e]
    simp only [eq,Law.plus,Law.minus,← Law.interchange,raw_joint,Sample.F,if_true]
    rfl
  simpa only [output,ht,↓reduceIte,add_zero,Sample.F] using raw_joint a y t

omit [DecidableEq Y] in
theorem output_group (d : ℕ) (w : Word) (h : Bin T) (i : Clock T) :
    (uniform d w).E (fun x => ∑ t, ind h i t * output a x t) =
      marked (retained a) d w h i := by
  have eq (x : Word) :
      (∑ t, ind h i t * output a x t) =
        (∑ t, ind h i t * retained a x t) + ind h i (Fin.last (T+1)) * (1-∑ t, retained a x t) := by
    simp [output,mul_add,sum_add_distrib]
  simp only [eq,Law.plus,Law.scale,Law.minus,Law.constE,marked,budget,gain,one_mul]
  ring
end
end FlowShop.CurrentPaths.Joint.Endpoints
