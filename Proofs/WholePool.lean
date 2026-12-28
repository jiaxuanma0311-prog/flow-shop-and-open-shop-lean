import BlockEnd
import SegmentTransfer

namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop}
abbrev Op (s : Shop) := (build s).Op
abbrev Frame := ℕ × ℕ

def v (o : Op s) : Part s :=
  part o.1.isLt (idx_mem (s:=s) (j:=o.1.val) o.2.isLt)

theorem nominal (o : Op s) : (v o).nominal = 2^((build s).expn o) :=
  (nominal_eq (v o)).symm.trans (power_eq _ _ _).symm

def frame (t : Op s → ℕ) (o : Op s) : Frame :=
  ((build s).expn o, up (t o) (2^((build s).expn o)))

def pool (t : Op s → ℕ) (q : Frame) := univ.filter (fun o => frame t o = q)

def C := 8*(G+1)
def span (s : Shop) (k : ℕ) := 2^k * (C * (A s * B s)) / s.m

theorem frame_load {t : Op s → ℕ} (cert : (build s).Certificate t)
    (q : Frame) (i : ℕ) :
    ∑ o ∈ pool t q, atMachine (v o) i ≤ span s q.1 := by
  by_cases hi : i < s.m
  · let p := build s
    let x : Fin s.m := ⟨i,hi⟩
    let z := q.2 * 2^q.1
    have sub : ∑ o ∈ pool t q, p.w x o.1 o.2.val ≤ C * p.R := by
      apply le_trans _ (cert.cost x q.1 z)
      unfold FlowShop.Windows.batch
      apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun o => frame t o = q) univ))
      apply sum_le_sum
      intro o ho
      have e := (mem_filter.mp ho).2
      have eq : p.expn o = q.1 := congrArg Prod.fst e
      have key : stamp (t o) (2^q.1) = z := by
        have d : up (t o) (2^(p.expn o)) = q.2 := congrArg Prod.snd e
        rw [eq] at d
        rw [stamp,d]
      simp only [key,ite_true,Paths.classW,show (build s).expn o = q.1 from eq]
      exact le_rfl
    have frac : (∑ o ∈ pool t q, coeff s (v o).job (v o).key i) ≤ (C:ℚ) := by
      have eq (o : Op s) :
          coeff s (v o).job (v o).key i = (p.w x o.1 o.2.val:ℚ) / p.R :=
        (coeff_eq o.1 x o.2.val o.2.isLt).symm
      simp_rw [eq]
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr p.pos)]
      exact_mod_cast sub
    apply (Nat.le_div_iff_mul_le s.pos).mpr

    have total : (∑ o ∈ pool t q, (atMachine (v o) i:ℚ)) * s.m ≤
        (2:ℚ)^q.1 * (C * (A s * B s)) := by
      rw [sum_mul]
      have eq (o) (ho : o ∈ pool t q) :
          (atMachine (v o) i:ℚ)*s.m =
            coeff s (v o).job (v o).key i * ((2:ℚ)^q.1 * (A s*B s)) := by
        have e : (build s).expn o = q.1 := congrArg Prod.fst (mem_filter.mp ho).2
        rw [contribution,nominal,e,Nat.cast_pow,Nat.cast_ofNat]
      rw [sum_congr rfl eq,← sum_mul,mul_left_comm ((2:ℚ)^q.1) (C:ℚ)]
      exact mul_le_mul_of_nonneg_right frac (by positivity)
    exact_mod_cast total
  · have zero (o : Op s) : atMachine (v o) i = 0 :=
      if_neg (fun h => hi (mem_support.mp h).1)
    simp only [zero,sum_const_zero,Nat.zero_le]


end
end FlowShop.Whole

