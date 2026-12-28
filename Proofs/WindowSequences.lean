import InnerWalk
import Mathlib.Data.Finset.Powerset
namespace SharpFlow.Inner
open FlowShop.Walk Finset
open scoped Classical
noncomputable section
def choices (P W : ℕ) := univ.filter (fun f : Fin P → Fin W => Monotone f)
theorem choices_bound (P W : ℕ) : (choices P W).card ≤ (P+W).choose P := by
  let g := fun (f : Fin P → Fin W) (i : Fin P) => i.val + (f i).val
  have mono (f) (h : f ∈ choices P W) : StrictMono (g f) := by
    intro i j lt
    exact Nat.add_lt_add_of_lt_of_le lt ((mem_filter.mp h).2 lt.le)
  have t : (choices P W).card ≤ ((range (P+W)).powersetCard P).card := by
    apply card_le_card_of_injOn (fun f => univ.image (g f))
    · intro f hf
      apply mem_powersetCard.mpr
      constructor
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (Nat.add_lt_add i.isLt (f i).isLt)
      · rw [card_image_of_injective _ (mono f hf).injective,card_univ,Fintype.card_fin]
    · intro f hf k hk eq
      have eq' : Set.range (g f) = Set.range (g k) := by
        simpa using (congrArg (fun v : Finset ℕ => (v : Set ℕ)) eq)
      have h := ((mono f hf).range_inj (mono k hk)).mp eq'
      funext i
      exact Fin.ext (Nat.add_left_cancel (congrFun h i))
  simpa only [card_powersetCard,card_range] using t

set_option maxHeartbeats 1200000 in
theorem binom {P W : ℕ} (size : 256*W ≤ P) (pos : 1 ≤ W) :
    ((P+W).choose P : ℝ)*(19/20)^P ≤ 1/4 := by
  have b : (256:ℝ)^P * ↑((P+W).choose P) ≤ 257^(P+W) := by
    rw [show (257:ℝ)=256+1 by norm_num,add_pow]
    simpa only [one_pow,mul_one] using (single_le_sum
      (f:=fun i => (256:ℝ)^i*1^(P+W-i)*((P+W).choose i : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega : P < P+W+1)))
  have step : (257:ℝ)/256*(19/20) ≤ 31/32 := by norm_num
  have small : ((31:ℝ)/32)^256*257 ≤ 1/4 := by norm_num
  calc
    _ ≤ (257:ℝ)^(P+W)/256^P*(19/20)^P := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact b
    _ = ((257:ℝ)/256*(19/20))^P*257^W := by
      rw [pow_add,mul_pow,show ((257:ℝ)/256)^P = 257^P/256^P from div_pow _ _ _]; ring
    _ ≤ ((31:ℝ)/32)^P*257^W := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) step P) (by positivity)
    _ ≤ ((31:ℝ)/32)^(256*W)*257^W := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) size) (by positivity)
    _ = (((31:ℝ)/32)^256*257)^W := by rw [pow_mul,mul_pow]
    _ ≤ ((1:ℝ)/4)^W := pow_le_pow_left₀ (by positivity) small _
    _ ≤ 1/4 := by
      simpa using (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1:ℝ)/4) (by norm_num) pos)

variable {X Z : Type} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
theorem traversal {t W : ℕ} (size : 256*W ≤ t+1) (pos : 1 ≤ W)
    (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : (Fin (t+1) → Fin W) → ℕ → X → Bool)
    (small : ∀ f ∈ choices (t+1) W,
      ∑ i ∈ range (t+1), density (A f i) ≤ (9/10:ℝ)*(t+1))
    (hit : Finset (X × (Fin t → Z)))
    (witness : ∀ u ∈ hit, ∃ f, Monotone f ∧ allHits step (A f) t u = true) :
    freq hit ≤ 1/4 := by
  let B := fun f => univ.filter fun x => allHits step (A f) t x = true
  let k := (Fintype.card (X × (Fin t → Z)) : ℝ)
  have posk : 0 < k := by unfold k; positivity
  have per (f) (hf : f ∈ choices (t+1) W) : ((B f).card : ℝ) ≤ (19/20:ℝ)^(t+1)*k := by
    have z := average_bound step mix (A f) t (small f hf)
    rw [density_card] at z
    exact (div_le_iff₀ posk).mp z
  have cover : hit ⊆ (choices (t+1) W).biUnion B := by
    intro v hv
    obtain ⟨f,m,e⟩ := witness v hv
    exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  apply (div_le_iff₀ posk).mpr
  calc
    _ ≤ ∑ f ∈ choices (t+1) W, ((B f).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _f ∈ choices (t+1) W, (19/20:ℝ)^(t+1)*k := sum_le_sum per
    _ = ((choices (t+1) W).card:ℝ)*(19/20:ℝ)^(t+1)*k := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ (((t+1+W).choose (t+1) : ℝ)*(19/20:ℝ)^(t+1))*k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (choices_bound _ _)) (by positivity)) posk.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (binom size pos) posk.le
end
end SharpFlow.Inner
