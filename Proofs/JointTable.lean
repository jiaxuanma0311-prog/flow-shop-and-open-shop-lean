import JointScan
import Resolution
import SmallWindow
namespace FlowShop.CurrentPaths.Joint
open Finset Real Records Records.Sample
noncomputable section
namespace Table
variable {J T : ℕ}
abbrev Cell (J T : ℕ) := Fin J × Clock T
def strip (z : Cell J T) : ℕ × ℕ := (z.1.val,z.2.val)
theorem inject : Function.Injective (strip (J:=J) (T:=T)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def slots (J T : ℕ) (A : Finset (ℕ × ℕ)) :=
  (finite (Fin J) T).filter (fun z => strip z ∈ A)
def totalWeight (A : Finset (ℕ × ℕ)) (J T : ℕ) (s : ℝ) : ℝ :=
  (slots J T A).card + J*s
def weight (A : Finset (ℕ × ℕ)) (s : ℝ) (z : Cell J T) : ℝ :=
  (if z ∈ slots J T A then 1 else 0) + if z.2 = Fin.last (T+1) then s else 0
def refLaw (A : Finset (ℕ × ℕ)) (s : ℝ) (z : Cell J T) : ℝ :=
  weight A s z / totalWeight A J T s
def B (A : Finset (ℕ × ℕ)) (J T : ℕ) := ((slots J T A).card:ℝ)/J

variable (A : Finset (ℕ × ℕ)) {s : ℝ}

theorem slot_count : (slots J T A).card ≤ A.card := by
  have sub : (slots J T A).image strip ⊆ A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  simpa [card_image_of_injective _ inject] using card_le_card sub

theorem weight_total : ∑ z : Cell J T, weight A s z = totalWeight A J T s := by
  unfold weight totalWeight
  rw [sum_add_distrib]
  have last : (∑ z : Cell J T, if z.2 = Fin.last (T+1) then s else 0) = J*s := by
    rw [Fintype.sum_prod_type]; simp
  rw [last]
  simp [← sum_filter]

theorem weight_finite :
    ∑ z ∈ finite (Fin J) T, weight A s z = ((slots J T A).card:ℝ) := by
  have e (z) (h : z ∈ finite (Fin J) T) :
      weight A s z = if strip z ∈ A then 1 else 0 := by
    have u := (mem_filter.mp h).2
    have hn : z.2 ≠ Fin.last (T+1) := fun eq => by rw [eq] at u; exact lt_irrefl _ u
    simp [weight,slots,h,hn]
  rw [sum_congr rfl e,← sum_filter]
  simp [slots]

theorem total_pos (hj : 0 < J) (sp : 0 < s) : 0 < totalWeight A J T s := by
  unfold totalWeight; positivity
theorem ref_nn (hj : 0 < J) (sp : 0 < s) (z : Cell J T) : 0 ≤ refLaw A s z := by
  apply div_nonneg _ (total_pos A hj sp).le
  unfold weight; split_ifs <;> linarith
theorem ref_total (hj : 0 < J) (sp : 0 < s) :
    ∑ z : Cell J T, refLaw A s z = 1 := by
  simp only [refLaw,div_eq_mul_inv,← sum_mul,weight_total]
  exact mul_inv_cancel₀ (total_pos A hj sp).ne'
theorem ref_size (hj : 0 < J) :
    ∑ z ∈ finite (Fin J) T, refLaw A s z = B A J T / (B A J T + s) := by
  simp only [refLaw,div_eq_mul_inv,← sum_mul,weight_finite, B,totalWeight]
  have jp : (J:ℝ) ≠ 0 := by positivity
  have g : ((slots J T A).card:ℝ)* (J:ℝ)⁻¹ + s =
      ((slots J T A).card + J*s) * (J:ℝ)⁻¹ := by field_simp; ring
  rw [g,mul_inv_rev]
  field_simp

theorem ac (a : Sample (Fin J) T) (hj : 0 < J) (sp : 0 < s)
    (allowed : ∀ x u, (a.step x u).val < T+1 → ((a.label x).val,(a.step x u).val) ∈ A)
    (p : Cell J T) (pos : 0 < a.F p) : 0 < refLaw A s p := by
  refine div_pos ?_ (total_pos A hj sp)
  by_cases h : p.2.val < T+1
  · have e : strip p ∈ A := a.support (fun i t => (i.val,t.val) ∈ A) allowed p pos h
    have m : p ∈ slots J T A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,e⟩
    unfold weight
    rw [if_pos m]
    split <;> linarith
  · have u : p.2 = Fin.last (T+1) := by
      apply Fin.ext
      have := p.2.isLt
      rw [Fin.val_last]; omega
    unfold weight
    rw [if_pos u]
    split <;> linarith
end Table
end
end FlowShop.CurrentPaths.Joint

