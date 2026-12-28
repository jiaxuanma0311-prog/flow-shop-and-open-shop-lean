import Occupancy

/-! Integral versions of the child and leaf inequalities of Lemma 6. -/
namespace FlowShop.Entropy
open Real Finset MeasureTheory intervalIntegral
variable {I : Type} [Fintype I]

/-- Integrate the child estimate on a slot, including the cyclic
permutation of sibling outputs and the averaging of occupancies. -/
theorem child_integral (a b x y : I → ℝ) (perm : Equiv.Perm I) {c X Y A l : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) (ha : 0 ≤ A)
    (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hX : 0 < X) (hY : 0 < Y)
    (bc : ∑ i, b i = (Fintype.card I : ℝ)*c)
    (xm : ∑ i, x i = (Fintype.card I : ℝ)*X)
    (ym : ∑ i, y i = (Fintype.card I : ℝ)*Y)
    (flow : ∀ i, a i = (1-l)*A + l*b (perm i)) :
    ∑ i, (a i * phi (x i) (y i) - l*h (b i)) ≤
      (Fintype.card I : ℝ) * ((1-l)*A*phi X Y + l*c*phi X Y - l*h c) := by
  let n := (Fintype.card I : ℝ)
  let f := fun i t => a i * log (seg (x i) (y i) t) - l*h (b i)
  let g := fun t => n*((1-l)*A*log (seg X Y t) + l*c*log (seg X Y t) - l*h c)
  have fi : ∀ i ∈ (univ : Finset I), IntervalIntegrable (f i) volume 0 1 := by
    intro i _
    exact ((seg_integrable (hx i) (hy i)).const_mul (a i)).sub (intervalIntegrable_const _)
  have si := seg_integrable hX hY
  have gi : IntervalIntegrable g volume 0 1 :=
    (((si.const_mul ((1-l)*A)).add (si.const_mul (l*c))).sub
      (intervalIntegrable_const _)).const_mul n
  have point : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, f i t) ≤ g t := by
    intro t ht
    have cm : ∑ i, seg (x i) (y i) t = n*seg X Y t := by
      unfold seg n
      rw [sum_add_distrib,← sum_mul,sum_sub_distrib,ym,xm]
      ring
    exact child_bound a b (fun i => b (perm i)) (fun i => seg (x i) (y i) t)
      hl hl' ha (fun i => hb _) (fun i => seg_pos (hx i) (hy i) ht) hc
      (seg_pos hX hY ht) ((Equiv.sum_comp perm b).trans bc) cm
      (Equiv.sum_comp perm (fun i => h (b i))) flow
  have fsum : IntervalIntegrable (fun t => ∑ i, f i t) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ fi
  have bound := integral_mono_on zero_le_one fsum gi point
  have eq : ∀ i, (∫ t in (0:ℝ)..1, f i t) = a i * phi (x i) (y i) - l*h (b i) := by
    intro i
    unfold f phi
    rw [intervalIntegral.integral_sub ((seg_integrable (hx i) (hy i)).const_mul (a i))
      (intervalIntegrable_const _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp
  rw [intervalIntegral.integral_finset_sum fi] at bound
  simp_rw [eq] at bound
  unfold g at bound
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ((si.const_mul ((1-l)*A)).add (si.const_mul (l*c)))
    (intervalIntegrable_const _), intervalIntegral.integral_add (si.const_mul ((1-l)*A)) (si.const_mul (l*c)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at bound
  simpa only [n,phi, sub_zero,one_smul] using bound

end FlowShop.Entropy
