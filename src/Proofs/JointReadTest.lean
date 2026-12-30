import JointScales
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace
noncomputable section
variable {T : ℕ} {X : Type} {s l δ : ℝ} {c : Config}

def tally (f : Clock T → ℝ) (u : Trace X T) := u.count (fun e => f e.b)

theorem push (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    (t : Clock T) (f : Clock T → ℝ) (rel : (1+2*c.β)*l = s)
    (x : ℝ)
    (a : p.E (tally f) ≤ l*(p.E (fun u => f u.out)+x))
    (b : ∀ v, (q v).E (tally f) ≤ s*(after q f v+x)) :
    (branch c t p q).E (tally f) ≤ s*((branch c t p q).E (fun u => f u.out)+x) := by
  have d := p.mono (f:=fun u => (q u.out).E (tally f))
    (g:=fun u => s*(after q f u.out+x)) (fun i => b _)
  rw [Law.scale,Law.plus,Law.constE] at d
  rw [branch,Law.forkE,Law.forkE,additive p q (tally f) (count_add _),seqE]
  simp only [append]
  have w := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left (b t) (sub_nonneg.mpr c.hi)))
    (mul_le_mul_of_nonneg_left (add_le_add a d) c.lo)
  refine w.trans (le_of_eq ?_)
  unfold after
  linear_combination ((p.E (fun u => f u.out) + x)/2)*rel

theorem reset_test (c : Config) (flag : Bool) (t : Clock T) (p : Law (Trace X T))
    (f : Clock T → ℝ) (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1) :
    p.E (fun u => f u.out) ≤ (correct c flag t p).E (fun u => f u.out) + 2*c.η := by
  have h := correction c flag t p (fun i => 0-f i)
    (fun i => abs_le.mpr ⟨by dsimp; linarith [f1 i],by dsimp; linarith [f0 i]⟩)
  simp only [Law.minus,Law.constE] at h
  linarith

/-- Each node contributes at most twice the marking probability to
the difference between leaf averages and its own exit, independently
of its budget. Deletions only reduce a nonnegative test. -/
theorem read_test (step : X → Clock T → Clock T)
    (f : Clock T → ℝ) (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1)
    (tr : Tree c X s) (t : Clock T) :
    (Tree.run step tr t).E (tally f) ≤
      s*((Tree.run step tr t).E (fun u => f u.out)+tr.depth*(2*c.η)) := by
  induction tr generalizing t with
  | leaf p => simp [Tree.run,Law.mapE,tally,count,Tree.depth]
  | cut hp =>
    simp only [Tree.run,Law.ptE,tally,count,List.map_nil,List.sum_nil,
      Tree.depth,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg hp.le (f0 _)
  | @node l s rel flag a b ha hb =>
    let m := max a.depth b.depth
    have left (u) := (ha u).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show (a.depth:ℝ) ≤ (m:ℝ) by exact_mod_cast le_max_left _ _)
        (by linarith [c.nn] : 0 ≤ 2*c.η))) a.positive.le)
    have right' (u) := (hb u).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show (b.depth:ℝ) ≤ (m:ℝ) by exact_mod_cast le_max_right _ _)
        (by linarith [c.nn] : 0 ≤ 2*c.η))) b.positive.le)
    let p := branch c t (Tree.run step a t) (Tree.run step b)
    have res := reset_test c flag t p f f0 f1
    rw [Tree.run,Tree.depth,Nat.cast_add,Nat.cast_one]
    apply le_trans (count_correct c p flag t (f:=fun i => f i.b) (fun i => f0 i.b))
    apply le_trans (push _ (Tree.run step b) t f rel (m*(2*c.η)) (left t) right')
    apply mul_le_mul_of_nonneg_left _ b.positive.le
    change p.E _ + (m:ℝ)*_ ≤ (correct c flag t p).E _ + ((m:ℝ)+1)*_
    linarith

end
end FlowShop.CurrentPaths.Joint.Endpoints
