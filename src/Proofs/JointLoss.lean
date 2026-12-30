import JointMoments
namespace FlowShop.CurrentPaths.Joint
open Finset Real FlowShop.ResetKernel
noncomputable section
variable {X : Type} {T : ℕ} {c : Config} {s l δ : ℝ}
namespace Trace
theorem correction_loss (p : Law (Trace X T)) (flag : Bool) (t : Clock T)
    (step : X → Clock T → Clock T) (hp : ValidLaw step t p)
    (st : Stats p s) (sp : 0 < s) (dp : 0 < δ) (small : c.η ≤ δ^2/2) :
    (correct c flag t p).E lost ≤ p.E lost + s*δ := by
  cases flag
  · exact le_add_of_nonneg_right (mul_pos sp dp).le
  simp only [correct,↓reduceIte,Law.trimE]
  apply add_le_add le_rfl
  let y := fun z => (p.read z).out
  let m := fun i => weight p.w y c.η (i,true)
  have mn (i) : 0 ≤ m i := nonneg p.nn p.norm c.nn c.cap (i,true)
  have mw (i) : m i ≤ p.w i := by
    have b : 0 ≤ weight p.w y c.η (i,false) := nonneg p.nn p.norm c.nn c.cap _
    exact (le_add_of_nonneg_left b).trans_eq (pair_weight _ _ _ i)
  have mt : ∑ i, m i = c.η :=
    (hasSum_fintype m).unique (reset_branch (y:=y) p.nn p.norm c.nn c.cap)
  have point (i) :
      δ*s * (m i * (lost (erase t (p.read i)) - lost (p.read i))) ≤
      δ^2/4 * (p.w i * (p.read i).gross^2) + s^2*m i := by
    have z : lost (erase t (p.read i)) - lost (p.read i) ≤ (p.read i).gross := by
      simpa [lost,erase,size] using (hp i).bounded
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (mn i)) (mul_pos dp sp).le).trans ?_
    have k := mul_nonneg (mn i) (sq_nonneg (δ*(p.read i).gross/2-s))
    have v := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mw i) (sq_nonneg (p.read i).gross)) (sq_nonneg δ)
    linarith
  have a := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,mt] at a
  apply le_of_mul_le_mul_left _ (mul_pos dp sp)
  refine a.trans ?_
  have h := mul_le_mul_of_nonneg_left st.second (by positivity : 0 ≤ δ^2/4)
  unfold Law.E at h
  linarith [mul_le_mul_of_nonneg_left small (sq_nonneg s)]

theorem branch_loss (t : Clock T) (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    {a b : ℝ} (left : p.E lost ≤ l*a) (right : ∀ u, (q u).E lost ≤ s*b)
    (rel : (1+2*c.β)*l = s) :
    (branch c t p q).E lost ≤ s*((a+b)/2) := by
  have h : (seq p q).E lost ≤ l*a+s*b := by
    rw [additive p q lost lost_add]
    exact add_le_add left ((p.mono (g:=fun _ => s*b) (fun _ => right _)).trans_eq (p.constE _))
  rw [branch,Law.forkE]
  have z := add_le_add (add_le_add (mul_le_mul_of_nonneg_left left
    (by norm_num : (0:ℝ) ≤ 1/2)) (mul_le_mul_of_nonneg_left (right t)
      (sub_nonneg.mpr c.hi))) (mul_le_mul_of_nonneg_left h c.lo)
  refine z.trans (le_of_eq ?_)
  linear_combination (a/2)*rel
end Trace
open Trace
namespace Tree
def cutFraction : {s : ℝ} → Tree c X s → ℝ
  | _, .leaf _ => 0
  | _, .cut _ => 1
  | _, .node _ _ a b => (a.cutFraction+b.cutFraction)/2
def depth : {s : ℝ} → Tree c X s → ℕ
  | _, .leaf _ => 0
  | _, .cut _ => 0
  | _, .node _ _ a b => max a.depth b.depth + 1

theorem loss (step : X → Clock T → Clock T) (adv : ∀ x t, t ≤ step x t)
    (tr : Tree c X s) (t : Clock T) (dp : 0 < δ) (small : c.η ≤ δ^2/2) :
    (run step tr t).E lost ≤ s*(tr.cutFraction+tr.depth*δ) := by
  induction tr generalizing t with
  | leaf p => simp [run,cutFraction,depth,Law.mapE,lost,size]
  | cut h => simp [run,cutFraction,depth,lost,size]
  | @node l s h flag a b ha hb =>
    rw [run,cutFraction,depth]
    have v := valid_branch c _ _ (valid step adv a t) (valid step adv b)
    have z := branch_stats t _ _ (stats step a t) (stats step b) a.positive b.positive h
    refine (correction_loss _ _ _ step v z b.positive dp small).trans ?_
    refine (add_le_add (branch_loss t _ _ (ha t) hb h) le_rfl).trans ?_
    have x : (a.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_left _ _
    have y : (b.depth:ℝ) ≤ ↑(max a.depth b.depth) := by exact_mod_cast le_max_right _ _
    push_cast at x y ⊢
    linarith [mul_le_mul_of_nonneg_left (add_le_add x y) (mul_pos b.positive dp).le]
end Tree
end
end FlowShop.CurrentPaths.Joint

