import T4.Pad
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

namespace FinalT4.Padding

variable {B D : Type} [Fintype B]

structure Slots (p s : B → Nat) (T : Nat) (f : Nat → Nat) : Prop where
  fin : ∀ a, a < 6 - load p → f a < T
  inj : ∀ a b, a < 6 - load p → b < 6 - load p → f a = f b → a = b
  clear : ∀ a, a < 6 - load p → ∀ y, 0 < p y → Apart (f a) 1 (s y) (p y)

/-- Each of the six copies uses the same free slots at the given vertex. -/
theorem slots (p s : B → Nat) {T : Nat} (ht : 6 ≤ T) : ∃ f, Slots p s T f := by
  let busy := Finset.univ.biUnion (fun y => Finset.Ico (s y) (s y + p y))
  let free := Finset.range T \ busy
  have size : busy.card ≤ load p := by
    unfold busy
    apply le_trans Finset.card_biUnion_le
    simp [Nat.card_Ico, load]
  have room : Fintype.card (Fin (6 - load p)) ≤ Fintype.card ↥free := by
    rw [Fintype.card_fin,Fintype.card_coe]
    apply le_trans _ (Finset.le_card_sdiff busy (Finset.range T))
    rw [Finset.card_range]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le room
  let f := fun a => if h : a < 6 - load p then (g ⟨a,h⟩).val else 0
  have mem : ∀ a, a < 6 - load p → f a ∈ free := by
    intro a ha
    simp only [f,dif_pos ha]
    exact (g ⟨a,ha⟩).property
  refine ⟨f,fun a ha => Finset.mem_range.mp (Finset.mem_sdiff.mp (mem a ha)).1,?_,?_⟩
  · intro a b ha hb e
    simp only [f,dif_pos ha,dif_pos hb] at e
    exact congrArg Fin.val (g.injective (Subtype.ext e))
  · intro a ha y _
    have h := (Finset.mem_sdiff.mp (mem a ha)).2
    apply Classical.byContradiction
    intro hbad
    apply h
    refine Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ y,Finset.mem_Ico.mpr ?_⟩
    unfold Apart at hbad
    omega

def Line (p s : B → Nat) (f : Nat → Nat)
    (old : B → D) (extra : Fin 3 → D) (r : Fin 3 → Nat) (q t : D → Nat) :=
  ∀ x, 0 < q x →
    (∃ y, x = old y ∧ q x = p y ∧ t x = s y) ∨
    (∃ k, x = extra k ∧ q x = 1 ∧ t x = f (r k) ∧ r k < 6 - load p)

variable {p s : B → Nat} {T : Nat} {f : Nat → Nat}
    {old : B → D} {extra : Fin 3 → D} {r : Fin 3 → Nat} {q t : D → Nat}

theorem Line.fin (l : Line p s f old extra r q t) (u : Slots p s T f)
    (ok : ∀ y, 0 < p y → s y + p y ≤ T) : ∀ x, 0 < q x → t x + q x ≤ T := by
  intro x hx
  rcases l x hx with ⟨y,_,a,b⟩ | ⟨k,_,a,b,h⟩
  · rw [a,b]
    exact ok y (a ▸ hx)
  · rw [a,b]
    exact u.fin _ h

theorem Line.sep (l : Line p s f old extra r q t) (u : Slots p s T f)
    (inj : Function.Injective r)
    (ok : ∀ y z, y ≠ z → 0 < p y → 0 < p z → Apart (s y) (p y) (s z) (p z)) :
    ∀ x w, x ≠ w → 0 < q x → 0 < q w → Apart (t x) (q x) (t w) (q w) := by
  intro x w ne hx hw
  rcases l x hx with ⟨y,rfl,a,b⟩ | ⟨i,rfl,a,b,h⟩ <;>
    rcases l w hw with ⟨z,rfl,c,d⟩ | ⟨j,rfl,c,d,h'⟩ <;> rw [a,b,c,d]
  · exact ok y z (fun e => ne (congrArg _ e)) (a ▸ hx) (c ▸ hw)
  · exact (u.clear _ h' _ (a ▸ hx)).symm
  · exact u.clear _ h _ (c ▸ hw)
  · have diff : f (r i) ≠ f (r j) := fun e => ne (congrArg extra (inj (u.inj _ _ h h' e)))
    unfold Apart
    omega

theorem shift_row (i : Fin 3) : Function.Injective (shift i) := by
  intro j k h
  unfold shift at h
  omega

theorem shift_col (i : Fin 3) : Function.Injective (fun k => shift k i) := by
  intro j k h
  change shift j i = shift k i at h
  unfold shift at h
  omega

end FinalT4.Padding

