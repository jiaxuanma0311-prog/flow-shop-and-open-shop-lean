import T1.Schedule

/-! The returned horizon equals the maximum completion. This includes
    the case of no represented batches, where the empty maximum is 0. -/
namespace FinalT1
open Finset

theorem Queue.last {α : Type} [DecidableEq α] (xs : Finset α) (time : α → ℕ)
    (before : α → α → Prop) [DecidableRel before] {i : α} (hi : i ∈ xs)
    (irr : ¬before i i) (last : ∀ k ∈ xs, k ≠ i → before k i) :
    Queue.elapsed xs time before i + time i = ∑ k ∈ xs, time k := by
  have eq : xs.filter (fun k => before k i) = xs.erase i := by
    ext k
    rw [mem_filter,mem_erase]
    exact ⟨fun h => ⟨fun ne => irr (ne ▸ h.2),h.1⟩,fun h => ⟨h.2,last k h.2 h.1⟩⟩
  rw [Queue.elapsed,eq,sum_erase_add _ _ hi]

namespace Shop
variable (s : Shop) (e z : s.Op → ℕ)

theorem last_slot (ne : (s.slots e z).Nonempty) :
    ∃ t ∈ s.slots e z, s.offset e z t + s.duration e z t = s.span e z := by
  obtain ⟨u,hu,top⟩ := (s.slots e z).exists_max_image Prod.fst ne
  let row := (s.slots e z).filter fun k => k.1 = u.1
  have h : row.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨t,ht,last⟩ := row.exists_max_image Prod.snd h
  obtain ⟨mem,eq⟩ := mem_filter.mp ht
  refine ⟨t,mem,Queue.last _ _ earlier mem (by simp [earlier]) ?_⟩
  intro k hk diff
  rcases (top k hk).lt_or_eq with lt|same
  · exact .inl (lt.trans_eq eq.symm)
  have le := last k (mem_filter.mpr ⟨hk,same⟩)
  exact .inr ⟨same.trans eq.symm,lt_of_le_of_ne le (fun e => diff (Prod.ext (same.trans eq.symm) e))⟩

theorem last_visit (t : ℕ × ℕ) (ht : t ∈ s.slots e z) :
    ∃ i : s.Op, s.key e z i = t ∧ s.work e z i + s.p i.val = s.duration e z t := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp ht
  have nonempty : s.active.Nonempty :=
    ⟨_,mem_image_of_mem (fun i : s.Op => s.mac i.val) (mem_univ k)⟩
  obtain ⟨a,_,attain⟩ := s.active.exists_mem_eq_sup nonempty
    (fun a => ∑ i ∈ s.lane e z (s.key e z k) a, s.p i.val)
  change s.duration e z (s.key e z k) = _ at attain
  have used : (s.lane e z (s.key e z k) a).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at attain
    have := s.work_le e z k
    have := k.property
    omega
  obtain ⟨i,hi,top⟩ := (s.lane e z (s.key e z k) a).exists_max_image (fun i => s.job i.val) used
  obtain ⟨mem,same⟩ := mem_filter.mp hi
  have keyeq : s.key e z i = s.key e z k := Prod.ext same.1 same.2
  have mi := (mem_filter.mp mem).2
  refine ⟨i,keyeq,?_⟩
  rw [work,keyeq,mi,attain]
  apply Queue.last _ (fun i => s.p i.val) (fun t u => s.job t.val < s.job u.val) hi (lt_irrefl _)
  intro j hj diff
  have mj := (mem_filter.mp (mem_filter.mp hj).1).2
  exact lt_of_le_of_ne (top j hj)
    (fun eq => diff (Subtype.ext (s.uniq _ _ eq (mj.trans mi.symm))))

theorem makespan_eq
    (route : ∀ i k : s.Op, i.val < k.val → s.job i.val = s.job k.val → z i < z k) :
    univ.sup (fun i => s.start e z i + s.p i) = s.span e z := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact_mod_cast ((s.integral e z route).times i trivial).2
  · rcases (s.slots e z).eq_empty_or_nonempty with h|ne
    · simp [span,h]
    obtain ⟨t,ht,last⟩ := s.last_slot e z ne
    obtain ⟨i,keyeq,busy⟩ := s.last_visit e z t ht
    apply le_trans _ (le_sup (b := i.val) (mem_univ _))
    rw [start,Visits.restore,if_pos i.property,partialStart,dif_pos i.property]
    change _ ≤ s.raw e z i + s.p i.val
    rw [raw,add_assoc,busy,keyeq,last]

end Shop
end FinalT1
