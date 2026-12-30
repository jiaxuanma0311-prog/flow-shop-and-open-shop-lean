import JobShop.BoolLocal

/-! Bounded read degrees and conflict neighbourhoods for a cleaned
    bounded-occurrence formula. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
variable {V E : Type} {φ : E → Clause V}

def touches (φ : E → Clause V) (e : E) : V ⊕ E → Prop
  | .inl v => ∃ i, (φ e).name i = v
  | .inr e' => e = e'

theorem touch_of_read (r : Row φ) (b : Bit φ) (h : b ∈ reads r) :
    touches φ r.1 (obj b) := by
  cases b with
  | inl u =>
    obtain ⟨i, _, rfl⟩ := mem_chosen.mp (inl_mem_reads.mp h)
    exact ⟨i, rfl⟩
  | inr s => rcases inr_mem_reads.mp h with rfl | rfl <;> rfl

variable [Fintype E] {Δ : ℕ}

def OccBound (φ : E → Clause V) (Δ : ℕ) : Prop :=
  ∀ v : V, (univ.filter fun e => ∃ i, (φ e).name i = v).card ≤ Δ

theorem touching_bound (h : OccBound φ Δ) (o : V ⊕ E) :
    (univ.filter fun e => touches φ e o).card ≤ Δ + 1 := by
  cases o with
  | inl v =>
    refine (card_le_card ?_).trans ((h v).trans (Nat.le_succ _))
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
  | inr e =>
    have hh : (univ.filter fun a => touches φ a (.inr e)) ⊆ ({e} : Finset E) := by
      intro a ha
      exact mem_singleton.mpr (mem_filter.mp ha).2
    exact (card_le_card hh).trans (by simp)

def rowBlock (φ : E → Clause V) (e : E) : Finset (Row φ) :=
  univ.image (fun t => ⟨e,t⟩)

omit [Fintype E] in
theorem rowBlock_card (φ : E → Clause V) (e : E) :
    (rowBlock φ e).card ≤ 27 := by
  refine card_image_le.trans ?_
  simpa using (φ e).size_upper

theorem row_obj_bound (h : OccBound φ Δ) (o : V ⊕ E) :
    (univ.filter fun r => ∃ b ∈ reads (φ := φ) r, obj b = o).card ≤ (Δ + 1) * 27 := by
  let S := univ.filter fun e => touches φ e o
  have hs : S.card ≤ Δ + 1 := touching_bound h o
  calc
    _ ≤ (S.biUnion (rowBlock φ)).card := by
      apply card_le_card
      intro r hr
      obtain ⟨b, hb, he⟩ := (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨r.1, mem_filter.mpr
        ⟨mem_univ _, he ▸ touch_of_read r b hb⟩, mem_image.mpr ⟨r.2, mem_univ _, rfl⟩⟩
    _ ≤ ∑ e ∈ S, (rowBlock φ e).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 27 := sum_le_sum fun e _ => rowBlock_card _ e
    _ = S.card * 27 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

theorem bit_degree (h : OccBound φ Δ) (b : Bit φ) :
    (univ.filter fun r => b ∈ reads r).card ≤ (Δ + 1) * 27 := by
  refine (card_le_card ?_).trans (row_obj_bound h (obj b))
  intro r hr
  exact mem_filter.mpr ⟨mem_univ _, b, (mem_filter.mp hr).2, rfl⟩

theorem relR_degree (h : OccBound φ Δ) (r : Row φ) :
    (univ.filter fun s => relR r s).card ≤ 5 * ((Δ + 1) * 27) := by
  let S := fun b : Bit φ => univ.filter fun s => ∃ b' ∈ reads (φ := φ) s, obj b' = obj b
  calc
    _ ≤ ((reads r).biUnion S).card := by
      apply card_le_card
      intro s hs
      obtain ⟨b, hb, b', hb', he⟩ := (mem_filter.mp hs).2
      exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨mem_univ _, b', hb', he.symm⟩⟩
    _ ≤ ∑ b ∈ reads r, (S b).card := card_biUnion_le
    _ ≤ ∑ _ ∈ reads r, (Δ + 1) * 27 := sum_le_sum fun b _ => row_obj_bound h (obj b)
    _ = (reads r).card * ((Δ + 1) * 27) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (mem_Icc.mp (reads_card r)).2

theorem relB_degree [Fintype V] (b : Bit φ) :
    (univ.filter fun b' => relB b b').card ≤ 27 := by
  cases b with
  | inl u =>
    let S := (univ : Finset Bool).image fun s => (.inl (u.1,s) : Bit φ)
    have hs : S.card ≤ 27 := card_image_le.trans (by simp)
    refine (card_le_card ?_).trans hs
    intro b hb
    have h := (mem_filter.mp hb).2
    cases b with
    | inr => cases h
    | inl v =>
      have he : u.1 = v.1 := Sum.inl.inj h
      exact mem_image.mpr ⟨v.2, mem_univ _, by rw [he]⟩
  | inr r =>
    let S := (rowBlock φ r.1).image fun s => (.inr s : Bit φ)
    have hs : S.card ≤ 27 := card_image_le.trans (rowBlock_card _ _)
    refine (card_le_card ?_).trans hs
    intro b hb
    have h := (mem_filter.mp hb).2
    cases b with
    | inl => cases h
    | inr s =>
      have he : r.1 = s.1 := Sum.inr.inj h
      exact mem_image.mpr ⟨s, by rw [he]; exact mem_image.mpr ⟨s.2, mem_univ _, rfl⟩, rfl⟩

end
end JS.BoolSys



