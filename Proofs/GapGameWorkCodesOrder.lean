import GapGameApplyCodes

namespace FlowShop.Game.Projection.Bundle.Apply.Raw.Indexed
set_option maxHeartbeats 1200000
variable {n A d : ℕ} {S : Type} [Fintype S]

/-- The missing condition is an order requirement, not a larger
    alphabet or an additional bit. -/
def Ordered (number : S ≃ Fin (Fintype.card S))
    (f : S ↪ (Fin (d+1) → Bool)) : Prop :=
  ∀ s t, number s < number t → toLex (f s) < toLex (f t)

theorem ordered (size : Fintype.card S ≤ n^A) (number : S ≃ Fin (Fintype.card S)) :
    Ordered number (code n A size number) := by
  intro s t lt
  exact word_lt _ lt ((number t).isLt.trans_le (size.trans Nat.lt_log2_self.le))

theorem unique {number : S ≃ Fin (Fintype.card S)}
    {f g : S ↪ (Fin (d+1) → Bool)} {y z : Fin (d+1) → Bool}
    (cf : Raw.Codes f y) (cg : Raw.Codes g z)
    (sf : Ordered number f) (sg : Ordered number g) : f = g := by
  ext s : 1
  suffices h : ∀ i : ℕ, ∀ s, (number s).val = i → f s = g s from h _ s rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro s e
    have lower {u v : S ↪ (Fin (d+1) → Bool)} {cap : Fin (d+1) → Bool}
        (valid : Raw.Codes v cap) (ord : Ordered number v)
        (agree : ∀ t, number t < number s → u t = v t) :
        ¬toLex (u s) < toLex (v s) := by
      intro h
      have bound := (Raw.le_iff _ _).mp ((valid _).mp ⟨s,rfl⟩)
      obtain ⟨t,ht⟩ := (valid _).mpr ((Raw.le_iff _ _).mpr (h.le.trans bound))
      have smaller : number t < number s := by
        rw [←ht] at h
        rcases lt_trichotomy (number t) (number s) with l|l|l
        · exact l
        · exact (h.ne (congrArg (fun i => toLex (v i)) (number.injective l))).elim
        · exact (h.asymm (ord s t l)).elim
      have eq : t = s := u.injective ((agree t smaller).trans ht)
      exact smaller.ne (congrArg number eq)
    have old : ∀ t, number t < number s → f t = g t := fun t lt =>
      ih _ (show (number t).val < i by rw [← e]; exact lt) t rfl
    exact toLex.injective (le_antisymm
      (le_of_not_gt (lower cf sf (fun t lt => (old t lt).symm)))
      (le_of_not_gt (lower cg sg old)))

variable [Nonempty S]
theorem unique_iff (size : Fintype.card S ≤ n^A)
    (number : S ≃ Fin (Fintype.card S)) {f : S ↪ Raw.Binary n A}
    {y : Raw.Binary n A} (validity : Raw.Codes f y) :
    Ordered number f ↔ f = code n A size number :=
  ⟨fun h => unique validity (valid size number) h (ordered size number),
    fun h => h.symm ▸ ordered size number⟩

omit [Nonempty S] in
/-- Swapping symbol numbers is visible in the ordered implementation. -/
theorem faithful (size : Fintype.card S ≤ n^A) :
    Function.Injective (fun i : S ≃ Fin (Fintype.card S) => code n A size i) := by
  intro i j eq
  ext s
  change code n A size i = code n A size j at eq
  have h := DFunLike.congr_fun eq s
  have hi := (i s).isLt.trans_le (size.trans Nat.lt_log2_self.le)
  have hj := (j s).isLt.trans_le (size.trans Nat.lt_log2_self.le)
  rcases lt_trichotomy (i s).val (j s).val with lt|lt|lt
  · exact (ne_of_lt (word_lt _ lt hj) (congrArg toLex h)).elim
  · exact lt
  exact (ne_of_lt (word_lt _ lt hi) (congrArg toLex h.symm)).elim

/-- Both dictionaries pass all old requirements, even with exactly
    the same upper endpoint and exactly the same width. -/
theorem ambiguous (size : Fintype.card S ≤ n^A) (i j : S ≃ Fin (Fintype.card S))
    (diff : i ≠ j) :
    Raw.Codes (code n A size i) (last n A S) ∧
    Raw.Codes (code n A size j) (last n A S) ∧
    code n A size i ≠ code n A size j :=
  ⟨valid size i,valid size j,fun h => diff (faithful size h)⟩

#print axioms unique_iff
end FlowShop.Game.Projection.Bundle.Apply.Raw.Indexed
