import JobShop.BoolRows

/-! Read sets, local satisfying tuples and conflict relations.
    Direct reads exclude the computed next state. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
variable {V E : Type} {φ : E → Clause V}

def obj : Bit φ → V ⊕ E
  | .inl u => .inl u.1
  | .inr r => .inr r.1

def chosen (r : Row φ) (i : Fin (φ r.1).width) : V × Bool :=
  ((φ r.1).name i, decide ((φ r.1).index r.2 i = 1))

def chosenShares (r : Row φ) : Finset (V × Bool) :=
  (univ.filter fun i => (φ r.1).index r.2 i ≠ 2).image (chosen r)

def direct (r : Row φ) : Finset (Bit φ) :=
  insert (.inr r) ((chosenShares r).image Sum.inl)

def reads (r : Row φ) : Finset (Bit φ) := insert (.inr (nextRow r)) (direct r)

theorem mem_chosen {r : Row φ} {u : V × Bool} :
    u ∈ chosenShares r ↔ ∃ i, (φ r.1).index r.2 i ≠ 2 ∧ chosen r i = u := by
  simp [chosenShares]

@[simp] theorem inl_mem_direct {r : Row φ} {u : V × Bool} :
    (.inl u : Bit φ) ∈ direct r ↔ u ∈ chosenShares r := by simp [direct]
@[simp] theorem inr_mem_direct {r t : Row φ} :
    (.inr t : Bit φ) ∈ direct r ↔ t = r := by simp [direct]
@[simp] theorem inl_mem_reads {r : Row φ} {u : V × Bool} :
    (.inl u : Bit φ) ∈ reads r ↔ u ∈ chosenShares r := by simp [reads]
@[simp] theorem inr_mem_reads {r t : Row φ} :
    (.inr t : Bit φ) ∈ reads r ↔ t = nextRow r ∨ t = r := by simp [reads]

theorem direct_sub (r : Row φ) : direct r ⊆ reads r := subset_insert _ _

theorem direct_inj (r : Row φ) : Set.InjOn (obj (φ := φ)) ↑(direct r) := by
  intro b hb b' hb' h
  replace hb : b ∈ direct r := hb
  replace hb' : b' ∈ direct r := hb'
  cases b with
  | inl u =>
    cases b' with
    | inl v =>
      obtain ⟨i, _, rfl⟩ := mem_chosen.mp (inl_mem_direct.mp hb)
      obtain ⟨j, _, rfl⟩ := mem_chosen.mp (inl_mem_direct.mp hb')
      have he := (φ r.1).distinct (show (φ r.1).name i = (φ r.1).name j from Sum.inl.inj h)
      rw [he]
    | inr => cases h
  | inr t =>
    cases b' with
    | inl => cases h
    | inr t' => rw [inr_mem_direct.mp hb, inr_mem_direct.mp hb']

theorem reads_card (r : Row φ) : (reads r).card ∈ Icc 1 5 := by
  apply mem_Icc.mpr
  refine ⟨card_pos.mpr ⟨.inr r, by simp⟩, ?_⟩
  have h : (chosenShares r).card ≤ 3 := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simpa using (φ r.1).upper
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans h))))

theorem occurs_all (used : ∀ v : V, ∃ e i, (φ e).name i = v) (b : Bit φ) :
    ∃ r, b ∈ reads r := by
  cases b with
  | inr r => exact ⟨r, by simp⟩
  | inl u =>
    rcases u with ⟨v, s⟩
    obtain ⟨e, i, rfl⟩ := used v
    let t := (φ e).index.symm (fun _ => if s then 1 else 0)
    refine ⟨⟨e,t⟩, inl_mem_reads.mpr (mem_chosen.mpr ⟨i, ?_, ?_⟩)⟩ <;>
      cases s <;> simp [chosen, t]

theorem rhs_local (r : Row φ) {z w : Bit φ → F}
    (h : ∀ b ∈ direct r, z b = w b) : rhs r z = rhs r w := by
  unfold rhs
  rw [h _ (by simp)]
  congr 1
  unfold Clause.term
  apply prod_congr rfl
  intro i _
  unfold Clause.factor
  split
  · rfl
  · next he => exact h _ (inl_mem_direct.mpr (mem_chosen.mpr ⟨i, he, rfl⟩))

theorem sat_local (r : Row φ) {z w : Bit φ → F}
    (h : ∀ b ∈ reads r, z b = w b) : sat r z ↔ sat r w := by
  unfold sat
  rw [h _ (by simp), rhs_local r (fun b hb => h b (direct_sub r hb))]

def tuple (r : Row φ) (z : Bit φ → F) (b : Bit φ) : F :=
  if b = .inr (nextRow r) then rhs r z else z b

theorem tuple_direct (r : Row φ) (z : Bit φ → F) (b : Bit φ) (hb : b ∈ direct r) :
    tuple r z b = z b := by
  apply if_neg
  rintro rfl
  exact nextRow_ne r (inr_mem_direct.mp hb)

theorem tuple_sat (r : Row φ) (z : Bit φ → F) : sat r (tuple r z) := by
  unfold sat
  rw [rhs_local r (tuple_direct r z)]
  simp [tuple]

theorem tuple_matches (r : Row φ) {z w : Bit φ → F} (h : sat r w)
    (hz : ∀ b ∈ direct r, z b = w b) (b : Bit φ) (hb : b ∈ reads r) :
    tuple r z b = w b := by
  rcases mem_insert.mp hb with he | he
  · rw [he]
    simpa [tuple] using (rhs_local r hz).trans h.symm
  · exact (tuple_direct r z b he).trans (hz b he)

def relR (r s : Row φ) : Prop := ∃ b ∈ reads r, ∃ b' ∈ reads s, obj b = obj b'
def relB (b b' : Bit φ) : Prop := obj b = obj b'

theorem relR_symm : Symmetric (relR (φ := φ)) := by
  rintro r s ⟨b, hb, b', hb', h⟩
  exact ⟨b', hb', b, hb, h.symm⟩

theorem relB_symm : Symmetric (relB (φ := φ)) := fun _ _ h => Eq.symm h

end
end JS.BoolSys

