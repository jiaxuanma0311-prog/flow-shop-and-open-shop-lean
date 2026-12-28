import Nominal
import Mathlib.Tactic.FieldSimp

/-! Rational coefficients for the original matrix, with exactly one
    nonzero contribution at each positive machine/job pair. -/
namespace FlowShop.Compression
open Finset FlowShop.Batching
noncomputable section

variable {s : Shop} {i j z : ℕ}

def coeff (s : Shop) (j z i : ℕ) : ℚ :=
  if i ∈ support s j z then
    (s.p i j:ℚ) * s.m / (nom s j z * (A s * B s)) else 0

theorem nonneg (s : Shop) (j z i : ℕ) : 0 ≤ coeff s j z i := by
  unfold coeff
  split <;> positivity

theorem disjoint {y : ℕ} (a : coeff s j z i ≠ 0) (b : coeff s j y i ≠ 0) : z = y := by
  have one : i ∈ support s j z := by
    by_contra h
    exact a (if_neg h)
  have two : i ∈ support s j y := by
    by_contra h
    exact b (if_neg h)
  exact (mem_support.mp one).2.2.symm.trans (mem_support.mp two).2.2

theorem Part.capacity (o : Part s) : o.machines.card * (o.duration * s.m) ≤
    o.nominal * (A s * B s) := by
  by_cases h : o.Short
  · rw [o.unit h,one_mul,show o.duration = least s o.job from h,Nat.mul_comm (least _ _)]
    exact Nat.mul_le_mul (support_width _ _ _) (least_load o.ok)
  · rw [o.singleton h,card_singleton,one_mul]
    exact o.upper

theorem l1 (hj : j < s.n) (hz : z ∈ keys s j) :
    ∑ i ∈ range s.m, coeff s j z i ≤ 1 := by
  let o := part hj hz
  have eq : nom s j z = o.nominal := nominal_eq o
  have pre : (∑ i ∈ range s.m, coeff s j z i) =
      ∑ _i ∈ o.machines, ((o.duration:ℚ)*s.m)/(o.nominal*(A s * B s)) := by
    unfold coeff
    rw [← sum_filter, eq, show ((range s.m).filter (fun i => i ∈ support s j z)) =
      o.machines from by
        ext x
        rw [mem_filter,mem_range]
        exact ⟨fun h => h.2, fun h => ⟨(mem_support.mp h).1,h⟩⟩]
    apply sum_congr rfl
    intro i h
    rw [o.time h]
    rfl
  rw [pre,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_one]
  · exact_mod_cast o.capacity
  · have h := o.posN
    have h' := o.posB
    have h'' := (bounds s).2.2.1
    positivity

theorem norm_sq (hj : j < s.n) (hz : z ∈ keys s j) :
    ∑ i ∈ range s.m, (coeff s j z i)^2 ≤ 1 := by
  have bound := l1 hj hz
  apply le_trans _ bound
  apply sum_le_sum
  intro i hi
  have hi1 := (single_le_sum (f:=coeff s j z) (fun k _ => nonneg s j z k) hi).trans bound
  rw [pow_two]
  exact mul_le_of_le_one_right (nonneg s j z i) hi1

theorem weighted_job (hi : i < s.m) :
    ∑ z ∈ keys s j, (nom s j z:ℚ) * coeff s j z i =
      (s.p i j:ℚ)*s.m/(A s * B s) := by
  by_cases pos : 0 < s.p i j
  · obtain ⟨hz, mem⟩ := belongs hi pos
    rw [sum_eq_single_of_mem _ hz]
    · have n : 0 < nom s j (owner s j i) := by
        unfold nom
        split <;> positivity
      have e : (nom s j (owner s j i):ℚ) ≠ 0 := (Nat.cast_pos.mpr n).ne'
      rw [coeff,if_pos mem,← mul_div_assoc,mul_div_mul_left _ _ e]
    · intro y _ ne
      have h : i ∉ support s j y := fun w => ne (mem_support.mp w).2.2.symm
      simp [coeff,h]
  · have e : s.p i j = 0 := by omega
    simp [coeff,e]

theorem machine_load (hi : i < s.m) :
    ∑ j ∈ range s.n, ∑ z ∈ keys s j, (nom s j z:ℚ) * coeff s j z i ≤ K s := by
  have eq : (∑ j ∈ range s.n, ∑ z ∈ keys s j, (nom s j z:ℚ) * coeff s j z i) =
      ∑ j ∈ range s.n, (s.p i j:ℚ)*s.m/(A s * B s) :=
    sum_congr rfl (fun _ _ => weighted_job hi)
  rw [eq]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← Nat.cast_sum,← div_eq_mul_inv]
  by_cases zero : B s = 0
  · simp [zero]
  · have h := (bounds s).2.2.1
    have t : 0 < B s := by omega
    apply (div_le_iff₀ (by positivity)).mpr
    have b := Nat.mul_le_mul (machine_bound hi) (bounds s).2.2.2.1
    exact_mod_cast b.trans_eq (show B s * (K s * A s) = K s * (A s * B s) by ac_rfl)

theorem machine_D (hi : i < s.m) :
    ∑ j ∈ range s.n, ∑ z ∈ keys s j, (nom s j z:ℚ) * coeff s j z i ≤ D s := by
  apply (machine_load hi).trans
  exact_mod_cast (show K s ≤ D s by have := (D_limits s).1; omega)

end
end FlowShop.Compression
