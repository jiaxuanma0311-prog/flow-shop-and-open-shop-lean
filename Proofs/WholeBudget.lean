import WholeSlots

namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop} {t : Op s → ℕ}
def kinds (s : Shop) := (times s).image (roundExp s)
def frames (t : Op s → ℕ) := (kinds s).biUnion
  (fun k => ((build s).stamps t k).image (fun z => (k,z)))
def rankOf (s : Shop) (q : Frame) := (q.2 * 2^q.1) * ((build s).H+1) + q.1

theorem present (t : Op s → ℕ) (o : Op s) : frame t o ∈ frames t := by
  have w : (build s).expn o ∈ kinds s := by
    apply mem_image.mpr
    refine ⟨(v o).duration,(v o).source,?_⟩
    exact (pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)) (nominal o)
  exact mem_biUnion.mpr ⟨(build s).expn o,w,mem_image.mpr
    ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ o,rfl⟩),rfl⟩⟩

def coeffBound := C + 2*(C+1)

theorem per_stamp (s : Shop) (q : Frame) :
    cost s q * s.m ≤ 2^q.1 * (coeffBound * (A s * B s)) := by
  rw [cost,add_mul,coeffBound,add_mul,mul_add]
  apply Nat.add_le_add (Nat.div_mul_le_self _ _)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < 2^q.1 by positivity))
  exact expansion_time (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem all_cost (h : (build s).Certificate t) {e : ℕ} (pow : K s ≤ 2^e) :
    ∑ q ∈ frames t, cost s q ≤ min (times s).card (1+e) * (120*coeffBound*B s) := by
  have small : (kinds s).card ≤ min (times s).card (1+e) := by
    apply le_min card_image_le
    apply le_trans _ (card_range (1+e)).le
    apply card_le_card
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    have u : roundExp s x ≤ e := by
      apply Compression.minimal
      apply le_trans (Nat.mul_le_mul (time_le hx) (bounds s).2.2.2.1)
      rw [show B s * (K s * A s) = K s * (A s * B s) by ac_rfl]
      exact Nat.mul_le_mul_right _ pow
    exact mem_range.mpr (by omega)
  apply le_trans _ (Nat.mul_le_mul_right _ small)
  rw [← smul_eq_mul,← sum_const]
  unfold frames
  rw [sum_biUnion (by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,eq⟩ := mem_image.mp hb
    exact ne (Prod.mk.inj eq).1.symm)]
  apply sum_le_sum
  intro k _
  rw [sum_image (by intro x _ y _ hxy; exact (Prod.mk.inj hxy).2)]
  apply Nat.le_of_mul_le_mul_right _ s.pos
  rw [sum_mul]
  apply le_trans (sum_le_sum (fun i _ => per_stamp s (k,i)))
  dsimp only
  rw [sum_const,smul_eq_mul,← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (h.count k))
    (per_type (size_product (bounds s).1 (bounds s).2.1 (D_limits s).2))

end
end FlowShop.Whole

