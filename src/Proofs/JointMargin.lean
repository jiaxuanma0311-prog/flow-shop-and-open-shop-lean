import JointAppendix
namespace FlowShop.CurrentPaths.Joint.Greedy
open Finset Kernel
noncomputable section
variable {T L : ℕ} (A : Finset (ℕ × ℕ))
open scoped Classical in
theorem exact_margin {P : ℕ} {Ω : Type} (p : Law Ω) (raw : Ω → List ℕ)
    (pad : Ω → Fin L → ℕ) (positive : 0 < L)
    (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ T)
    (inserted : ∀ i, (raw i).length ≤ L → (raw i).Sublist (List.ofFn (pad i)))
    (short : p.E (fun i => ((raw i).length:ℝ)) ≤ (L:ℝ)/4*(1+1/(P:ℝ)))
    (success : 3/4 ≤ p.E (fun i => if SharpFlow.Window.Reads (pad i) A then 1 else 0)) :
    1/2-(1/(P:ℝ))/4 ≤ p.E (fun i => bit (T+1) (run A (raw i) (0:Clock T))) := by
  let post := fun i => if SharpFlow.Window.Reads (pad i) A then (1:ℝ) else 0
  let pre := fun i => bit (T+1) (run A (raw i) (0:Clock T))
  have lp : 0 < (L:ℝ) := by positivity
  have pt (i) : (L:ℝ)*(post i-pre i) ≤ ((raw i).length:ℝ) := by
    by_cases e : (raw i).length ≤ L
    · have v : post i ≤ pre i := by
        unfold post pre bit
        split
        · next h =>
          rw [if_pos (Nat.lt_of_le_of_lt (sublist A (inserted i e) le_rfl) (finish A _ h rangeT))]
        · split <;> norm_num
      exact (mul_nonpos_of_nonneg_of_nonpos lp.le (sub_nonpos.mpr v)).trans (by positivity)
    · have m : post i-pre i ≤ 1 := by
        unfold post pre bit; split <;> split <;> norm_num
      exact (mul_le_of_le_one_right lp.le m).trans (by exact_mod_cast le_of_not_ge e)
  have eq := (p.mono (f:=fun i => (L:ℝ)*(post i-pre i)) (fun i => pt (p.read i))).trans short
  rw [Law.scale,Law.minus] at eq
  change 3/4 ≤ p.E post at success
  change 1/2-(1/(P:ℝ))/4 ≤ p.E pre
  have t : (L:ℝ)*(p.E post - p.E pre) ≤ L*((1+1/(P:ℝ))/4) := by linarith only [eq]
  linarith [le_of_mul_le_mul_left t lp]
end
end FlowShop.CurrentPaths.Joint.Greedy

namespace FlowShop.CurrentPaths.Joint.Family.Generator
open Forest Records Kernel Finset
open scoped Classical
noncomputable section
variable {J L P : ℕ} {Ω I U : Type} [Fintype U] [Nonempty U]
theorem exact_transfer (g : Generator J L P I U) (A : Finset (ℕ × ℕ))
    (path : Ω → Fin L → ℕ) (split : I × U ≃ Ω)
    (positive : 0 < L) (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ L*P)
    (inserted : ∀ k u, (g.raw k u).length ≤ L →
      (g.raw k u).Sublist (List.ofFn (path (split (k,u)))))
    (short : ∀ k, (draw U).E (fun u => ((g.raw k u).length:ℝ)) ≤
       (L:ℝ)/4*(1+1/(P:ℝ))) (k : Good A path split) (align : g.Alignment A k.val) :
    1/2-(1/(P:ℝ))/4 ≤ (g.sample A k.val).poll.E Trace.done := by
  have h := Greedy.exact_margin (P:=P) A (draw U) (g.raw k.val)
    (fun u => path (split (k.val,u))) positive rangeT (inserted _) (short _) k.property
  refine (h.trans_eq (align.clock (bit (L*P+1)))).trans ?_
  let a := g.sample A k.val
  change _ ≤ a.poll.E _
  rw [Sample.poll,Forest.traverse,Law.bindE]
  exact Law.mono _ (fun i => (align.impl i).comparison a.adv
    (fun _ => Greedy.mono _ _) a.start (L*P+1))
end
end FlowShop.CurrentPaths.Joint.Family.Generator
