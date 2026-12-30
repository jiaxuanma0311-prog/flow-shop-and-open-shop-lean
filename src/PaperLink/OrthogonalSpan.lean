import PaperLink.OrthogonalDimension
import PaperLink.OrthogonalPairs

namespace FlowShop.Game.Slice
noncomputable section

/-- Sum a function of z and the pullbacks of the centered functions,
one per direction. -/
def assemble (K A : Type) [Field K] [Fintype K] [Fintype A] [DecidableEq A] :
    (((A → K) → ℝ) × ((A → K) → zeroMean K)) →ₗ[ℝ] (Seed K A → ℝ) where
  toFun x t := x.1 t.2 + ∑ d, (x.2 d).val (lin d t)
  map_add' x y := by
    funext t
    change (x.1 t.2 + y.1 t.2) +
      (∑ d, ((x.2 d).val (lin d t) + (y.2 d).val (lin d t))) =
      (x.1 t.2 + ∑ d, (x.2 d).val (lin d t)) + (y.1 t.2 + ∑ d, (y.2 d).val (lin d t))
    rw [Finset.sum_add_distrib, add_add_add_comm]
  map_smul' c x := by
    funext t
    change c * x.1 t.2 + (∑ d, c * (x.2 d).val (lin d t)) =
      c * (x.1 t.2 + ∑ d, (x.2 d).val (lin d t))
    rw [mul_add, Finset.mul_sum]

variable {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
    (x : ((A → K) → ℝ) × ((A → K) → zeroMean K))

theorem assemble_apply (t : Seed K A) :
    assemble K A x t = x.1 t.2 + ∑ d, (x.2 d).val (lin d t) := rfl

/-- Averaging over the first seed coordinate recovers the base function. -/
theorem assemble_avg (z : A → K) :
    avg (fun a : K => assemble K A x (a,z)) = x.1 z := by
  have h (d : A → K) : avg (fun a : K => (x.2 d).val (lin d (a,z))) = 0 :=
    (translate (dot d z) (x.2 d).val).trans ((mem_zeroMean _).mp (x.2 d).property)
  simp_rw [assemble_apply, avg_add, avg_sum, h, avg_const]
  simp

/-- Testing against a centered function in one direction annihilates
the base term and every other direction. -/
theorem assemble_inner (d : A → K) (h : zeroMean K) :
    avg (fun t : Seed K A => assemble K A x t * h.val (lin d t)) =
      avg (fun b => (x.2 d).val b * h.val b) := by
  have hh := (mem_zeroMean _).mp h.property
  simp_rw [assemble_apply, add_mul, Finset.sum_mul]
  rw [avg_add, z_lin_orthogonal d x.1 h.val hh, zero_add, avg_sum]
  rw [Finset.sum_eq_single d]
  · simpa only [one_mul, avg_const] using
      z_lin_product d (fun _ => 1) (fun b => (x.2 d).val b * h.val b)
  · intro e _ hne
    exact lin_lin_orthogonal hne (x.2 e).val h.val hh
  · exact fun hn => (hn (Finset.mem_univ _)).elim

variable (K A)
theorem assemble_injective : Function.Injective (assemble K A) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  apply Prod.ext
  · funext z
    simpa only [hy, Pi.zero_apply, avg_const, Prod.fst_zero] using (assemble_avg y z).symm
  · funext d
    apply Subtype.ext
    funext b
    have hv : avg (fun a => (y.2 d).val a * (y.2 d).val a) = 0 := by
      simpa only [hy, Pi.zero_apply, zero_mul, avg_const] using
        (assemble_inner y d (y.2 d)).symm
    have hs := (div_eq_zero_iff.mp hv).resolve_right (card_pos K).ne'
    have hn (a : K) (_ : a ∈ Finset.univ) : 0 ≤ (y.2 d).val a * (y.2 d).val a :=
      mul_self_nonneg _
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hs b (Finset.mem_univ _))

/-- Injectivity and the dimension count prove that the orthogonal
summands span the entire space of real functions on seeds. -/
theorem assemble_bijective : Function.Bijective (assemble K A) :=
  ⟨assemble_injective K A,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_domain K A)).mp (assemble_injective K A)⟩

end
end FlowShop.Game.Slice
