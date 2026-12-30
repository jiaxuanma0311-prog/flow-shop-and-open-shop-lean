import UpperRound

namespace CurrentUpper
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression FlowShop.Whole
noncomputable section

/-- Rounding the positive entries of one job charges at most three machine
    counts even when some visits and entire jobs have zero processing time. -/
theorem single_area (s : Shop) (j : ℕ) :
    (∑ i ∈ univ.filter (fun i : PositiveEntry s => i.val.2.val = j),
      2^roundAt (B s) s.m (s.p i.val.1 i.val.2)) ≤ 3*s.m := by
  let J := univ.filter (fun i : PositiveEntry s => i.val.2.val = j)
  let a := fun i : PositiveEntry s => i.val.1.val
  let p := fun i : PositiveEntry s => s.p i.val.1 i.val.2
  by_cases live : J.Nonempty
  · obtain ⟨i,hi⟩ := live
    have hb : 0 < B s := i.property.trans_le (entry_bound i.val.1.isLt i.val.2.isLt)
    have hj : j < s.n := (mem_filter.mp hi).2 ▸ i.val.2.isLt
    have inj : Set.InjOn a J := by
      intro u hu v hv eq
      have e := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact Subtype.ext (Prod.ext (Fin.ext eq) (Fin.ext e))
    have sub : J.image a ⊆ range s.m := by
      intro x hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr t.val.1.isLt
    have num := card_le_card sub
    rw [card_image_of_injOn inj,card_range] at num
    have load : (∑ t ∈ J, p t) ≤ B s := by
      calc
        _ = ∑ l ∈ J.image a, s.p l j := by
          rw [sum_image inj]
          apply sum_congr rfl
          intro t ht
          exact congrArg (s.p (a t)) (mem_filter.mp ht).2
        _ ≤ ∑ l ∈ range s.m, s.p l j := sum_le_sum_of_subset sub
        _ ≤ _ := job_bound hj
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      _ = ∑ t ∈ J, 2^roundAt (B s) s.m (p t)*B s := by rw [←sum_mul]
      _ ≤ ∑ t ∈ J, (B s + 2*(p t*s.m)) := sum_le_sum fun _ _ => roundAt_pay hb
      _ = J.card*B s + 2*((∑ t ∈ J, p t)*s.m) := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←sum_mul]
      _ ≤ s.m*B s + 2*(B s*s.m) := by
        exact Nat.add_le_add (Nat.mul_le_mul_right _ num)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ load))
      _ = _ := by ring
  · rw [show univ.filter (fun i : PositiveEntry s => i.val.2.val = j) = ∅
      from not_nonempty_iff_eq_empty.mp live]
    simp

theorem after_blocks {C : Type} [DecidableEq C] [Fintype C] (li : Balancer)
    (s : Shop) (hm : 2 ≤ s.m) (plan : BlockPlan (singles s) C) :
    ∃ a b, Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
      ∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U := by
  obtain ⟨a,b,h,t,r⟩ := from_preparation li (prepare_singles s plan) hm
  exact ⟨a,b,h,t,(r _ le_rfl).1,fun _ _ hx hu => (r _ (real_lower (s:=s) hx hu)).1⟩

end
end CurrentUpper
