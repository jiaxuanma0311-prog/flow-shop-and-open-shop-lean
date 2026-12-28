import RouteSpectral

namespace SharpFlow.Tests.Ports
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [DecidableEq X]

/-- Hall's condition for a finite family of sets indexed by the vertices. -/
theorem hall (s : Finset X) (A : X → Finset X)
    (large : ∀ u ⊆ s, u.card ≤ (u.biUnion A).card) :
    ∃ f : X → X, (∀ x ∈ s, f x ∈ A x) ∧ Set.InjOn f ↑s := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases tight : ∃ t, t ⊂ s ∧ t.Nonempty ∧ t.card = (t.biUnion A).card
    · obtain ⟨t,sub,ne,eq⟩ := tight
      obtain ⟨f,hit,inj⟩ := ih t sub A (fun u hu => large u (hu.trans sub.1))
      let b := t.biUnion A
      let B := fun i => A i \ b
      have r (u) (hu : u ⊆ s \ t) : u.card ≤ (u.biUnion B).card := by
        have dis : Disjoint t u := Disjoint.mono_right hu disjoint_sdiff
        have lo := large (t ∪ u) (union_subset sub.1 (hu.trans sdiff_subset))
        rw [card_union_of_disjoint dis] at lo
        have cover : (t ∪ u).biUnion A ⊆ b ∪ (u.biUnion B) := by
          intro y hy
          obtain ⟨i,hi,z⟩ := mem_biUnion.mp hy
          rcases mem_union.mp hi with ht|hu
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i,ht,z⟩)
          by_cases h : y ∈ b
          · exact mem_union_left _ h
          exact mem_union_right _ (mem_biUnion.mpr ⟨i,hu,mem_sdiff.mpr ⟨z,h⟩⟩)
        have cmp := lo.trans ((card_le_card cover).trans (card_union_le _ _))
        rw [eq] at cmp
        exact Nat.le_of_add_le_add_left cmp
      obtain ⟨g,ok,hg⟩ := ih _ (sdiff_ssubset sub.1 ne) B r
      refine ⟨fun x => if x ∈ t then f x else g x,?_,?_⟩
      · intro x hx
        dsimp only; split
        · exact hit _ (by assumption)
        · exact (mem_sdiff.mp (ok _ (mem_sdiff.mpr ⟨hx,by assumption⟩))).1
      · intro x hx y hy e
        by_cases xt : x ∈ t <;> by_cases yt : y ∈ t <;> simp only [xt,yt,ite_true,ite_false] at e
        · exact inj xt yt e
        · have no := (mem_sdiff.mp (ok y (mem_sdiff.mpr ⟨hy,yt⟩))).2
          rw [←e] at no
          exact (no (mem_biUnion.mpr ⟨x,xt,hit _ xt⟩)).elim
        · have no := (mem_sdiff.mp (ok x (mem_sdiff.mpr ⟨hx,xt⟩))).2
          rw [e] at no
          exact (no (mem_biUnion.mpr ⟨y,yt,hit _ yt⟩)).elim
        · exact hg (mem_sdiff.mpr ⟨hx,xt⟩) (mem_sdiff.mpr ⟨hy,yt⟩) e
    rcases s.eq_empty_or_nonempty with eq|⟨i,hi⟩
    · subst s; exact ⟨id,by simp,Function.injective_id.injOn⟩
    have pos : 1 ≤ (A i).card := by
      simpa using large {i} (singleton_subset_iff.mpr hi)
    obtain ⟨v,hv⟩ := card_pos.mp pos
    let B := fun x => A x \ {v}
    have r (u) (hu : u ⊆ s.erase i) : u.card ≤ (u.biUnion B).card := by
      rcases u.eq_empty_or_nonempty with e|ne
      · simp [e]
      have sub : u ⊂ s := Finset.ssubset_of_subset_of_ssubset hu (erase_ssubset hi)
      have lt := lt_of_le_of_ne (large u sub.1) (fun e => tight ⟨u,sub,ne,e⟩)
      have cover : u.biUnion A ⊆ u.biUnion B ∪ {v} := by
        intro y hy
        obtain ⟨x,hx,z⟩ := mem_biUnion.mp hy
        by_cases h : y ∈ ({v} : Finset X)
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨z,h⟩⟩)
      have cmp := lt.trans_le ((card_le_card cover).trans (card_union_le _ _))
      rw [card_singleton] at cmp
      omega
    obtain ⟨g,ok,inj⟩ := ih _ (erase_ssubset hi) B r
    have exc (x) (hx : x ∈ s) (h : x ≠ i) : g x ≠ v := by
      exact fun e => (mem_sdiff.mp (ok x (mem_erase.mpr ⟨h,hx⟩))).2 (mem_singleton.mpr e)
    refine ⟨fun x => if x = i then v else g x,?_,?_⟩
    · intro x hx
      dsimp only; split
      · subst x; exact hv
      · exact (mem_sdiff.mp (ok x (mem_erase.mpr ⟨by assumption,hx⟩))).1
    · intro x hx y hy e
      by_cases xi : x = i <;> by_cases yi : y = i <;> simp only [xi,yi,ite_true,ite_false] at e
      · exact xi.trans yi.symm
      · exact (exc y hy yi e.symm).elim
      · exact (exc x hx xi e).elim
      · exact inj (mem_erase.mpr ⟨xi,hx⟩) (mem_erase.mpr ⟨yi,hy⟩) e

end
end SharpFlow.Tests.Ports

