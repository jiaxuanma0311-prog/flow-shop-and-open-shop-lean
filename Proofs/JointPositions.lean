import JointMass
namespace FlowShop.CurrentPaths.Joint
open Finset Real
noncomputable section
variable {X : Type} {T : ℕ} {c : Config} {s l : ℝ}
namespace Trace

theorem count_nn (u : Trace X T) {f : Tick X T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ u.count f := by
  apply List.sum_nonneg
  intro a h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact hf i

theorem count_correct (c : Config) (p : Law (Trace X T)) (flag : Bool) (t : Clock T)
    {f : Tick X T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (correct c flag t p).E (count f) ≤ p.E (count f) := by
  cases flag
  · exact le_rfl
  simp only [correct,↓reduceIte,Law.trimE]
  apply add_le_of_nonpos_right
  refine sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos ?_ ?_)
  · exact FlowShop.ResetKernel.nonneg p.nn p.norm c.nn c.cap _
  · exact sub_nonpos.mpr (by simpa [count,erase] using count_nn (p.read i) hf)

theorem count_branch (t : Clock T) (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    {a b : ℝ} (f : Tick X T → ℝ) (left : p.E (count f) ≤ l*a)
    (right : ∀ u, (q u).E (count f) ≤ s*b) (rel : (1+2*c.β)*l = s) :
    (branch c t p q).E (count f) ≤ s*((a+b)/2) := by
  have h : (seq p q).E (count f) ≤ l*a+s*b := by
    rw [additive p q _ (count_add f)]
    exact add_le_add left ((p.mono (g:=fun _ => s*b) (fun _ => right _)).trans_eq (p.constE _))
  rw [branch,Law.forkE]
  have z := add_le_add (add_le_add (mul_le_mul_of_nonneg_left left
    (by norm_num : (0:ℝ) ≤ 1/2)) (mul_le_mul_of_nonneg_left (right t)
      (sub_nonneg.mpr c.hi))) (mul_le_mul_of_nonneg_left h c.lo)
  refine z.trans (le_of_eq ?_)
  linear_combination (a/2)*rel

end Trace

namespace Forest
open Trace
variable (c : Config) (block : ℕ → Bool)
    (step : Word → Clock T → Clock T)
    (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w)
include hf

theorem grow_measure (d j : ℕ) (w : Word) (a : ℕ) (t : Clock T) :
    (Tree.run step (grow c block d j w a) t).E (count (fun e => f e.x))
      ≤ cap c j * (uniform d w).E f := by
  have leaf (d : ℕ) (w : Word) (a : ℕ) (t : Clock T) :
      (Tree.run step (grow c block d 0 w a) t).E (count (fun e => f e.x))
        ≤ cap c 0 * (uniform d w).E f := by
    simp [grow,Tree.run,Law.mapE,count,cap]
  induction d generalizing j w a t with
  | zero =>
    cases j with
    | zero => exact leaf _ _ _ _
    | succ j =>
      rw [grow,Tree.run,uniform,Law.ptE,Law.ptE]
      simpa [count] using mul_nonneg (positive c (j+1)).le (hf w)
  | succ d ih =>
    cases j with
    | zero => exact leaf _ _ _ _
    | succ j =>
      rw [grow,Tree.run,uniform,fairE]
      refine (count_correct c _ _ _ (f:=fun e => f e.x) (fun i => hf i.x)).trans ?_
      exact count_branch t _ _ _ (ih j _ (a+1) t) (ih (j+1) _ (a+1)) rfl

theorem measure (d k j : ℕ) (w : Word) (t : Clock T) :
    (traverse (choose c block j d k w) step t).E (count (fun e => f e.x))
      ≤ cap c j * (uniform d w).E f := by
  unfold traverse
  rw [Law.bindE]
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => rw [choose,Law.ptE]; exact grow_measure c block step f hf _ _ _ _ _
    | succ k =>
      rw [choose,Law.ptE,Tree.run,Law.ptE,uniform,Law.ptE]
      simpa [count] using mul_nonneg (positive c j).le (hf w)
  | succ d ih =>
    cases k with
    | zero => rw [choose,Law.ptE]; exact grow_measure c block step f hf _ _ _ _ _
    | succ k =>
      rw [choose,fairE,uniform,fairE]
      linarith [ih k (w ++ [false]),ih (k+1) (w ++ [true])]
end Forest
end
end FlowShop.CurrentPaths.Joint

