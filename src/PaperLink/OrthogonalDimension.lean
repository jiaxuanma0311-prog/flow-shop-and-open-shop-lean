import GameCode
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FlowShop.Game.Slice
open Module
noncomputable section

/-- The uniform average regarded as a real linear functional. -/
def meanMap (K : Type) [Fintype K] : (K → ℝ) →ₗ[ℝ] ℝ where
  toFun := avg
  map_add' f g := avg_add f g
  map_smul' c f := avg_mul c f

def zeroMean (K : Type) [Fintype K] : Submodule ℝ (K → ℝ) :=
  LinearMap.ker (meanMap K)

theorem mem_zeroMean {K : Type} [Fintype K] (f : K → ℝ) :
    f ∈ zeroMean K ↔ avg f = 0 := Iff.rfl

theorem finrank_zeroMean (K : Type) [Fintype K] [Nonempty K] :
    finrank ℝ (zeroMean K) = Fintype.card K - 1 := by
  have sur : Function.Surjective (meanMap K) := fun c => ⟨fun _ => c, avg_const c⟩
  have h := (meanMap K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_self, finrank_pi] at h
  unfold zeroMean
  omega

theorem finrank_z (K A : Type) [Fintype K] [Fintype A] [DecidableEq A] :
    finrank ℝ ((A → K) → ℝ) = Fintype.card K ^ Fintype.card A := by
  rw [finrank_pi, Fintype.card_fun]

/-- The base space contains the functions of z alone. -/
def liftZ (K A : Type) : ((A → K) → ℝ) →ₗ[ℝ] (Seed K A → ℝ) where
  toFun f t := f t.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem liftZ_injective (K A : Type) [Zero K] : Function.Injective (liftZ K A) := by
  intro f g h
  exact funext fun z => congrFun h (0,z)

/-- The d-th summand is the pullback of a centered function along lin d. -/
def liftDir {K A : Type} [Field K] [Fintype K] [Fintype A] (d : A → K) :
    zeroMean K →ₗ[ℝ] (Seed K A → ℝ) where
  toFun f t := f.val (lin d t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem liftDir_injective {K A : Type} [Field K] [Fintype K] [Fintype A] (d : A → K) :
    Function.Injective (liftDir d) := by
  intro f g h
  apply Subtype.ext
  funext b
  have e : f.val (lin d (b,0)) = g.val (lin d (b,0)) := congrFun h (b,0)
  simpa [lin,dot] using e

variable (K A : Type) [Field K] [Fintype K] [Fintype A] [DecidableEq A]

theorem finrank_liftZ :
    finrank ℝ (LinearMap.range (liftZ K A)) = Fintype.card K ^ Fintype.card A := by
  rw [LinearMap.finrank_range_of_inj (liftZ_injective K A), finrank_z]

omit [DecidableEq A] in
theorem finrank_liftDir {K A : Type} [Field K] [Fintype K] [Fintype A] (d : A → K) :
    finrank ℝ (LinearMap.range (liftDir d)) = Fintype.card K - 1 := by
  rw [LinearMap.finrank_range_of_inj (liftDir_injective d), finrank_zeroMean]

/-- The parameter space for the orthogonal decomposition has the same
dimension as the space of all real functions on seeds. -/
theorem finrank_domain :
    finrank ℝ (((A → K) → ℝ) × ((A → K) → zeroMean K)) =
      finrank ℝ (Seed K A → ℝ) := by
  rw [finrank_prod, finrank_pi, finrank_pi_fintype, finrank_pi]
  simp only [finrank_zeroMean, Finset.sum_const, Finset.card_univ, smul_eq_mul, Seed,
    Fintype.card_prod]
  have h := Nat.sub_add_cancel (show 1 ≤ Fintype.card K from Fintype.card_pos)
  calc
    _ = Fintype.card (A → K) * (Fintype.card K - 1 + 1) := by ring
    _ = _ := by rw [h, mul_comm]

theorem finrank_total :
    finrank ℝ (LinearMap.range (liftZ K A)) +
      (∑ d : A → K, finrank ℝ (LinearMap.range (liftDir d))) =
      finrank ℝ (Seed K A → ℝ) := by
  rw [← finrank_domain K A, finrank_prod, finrank_pi_fintype ℝ (M := fun _ : A → K => ↥(zeroMean K))]
  simp only [finrank_liftZ, finrank_liftDir, finrank_z, finrank_zeroMean]

end
end FlowShop.Game.Slice
