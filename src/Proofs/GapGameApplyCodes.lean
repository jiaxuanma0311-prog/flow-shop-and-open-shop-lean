import GapGameApplyProtect
namespace FlowShop.Game.Projection.Bundle.Apply.Raw
variable {n d A : ℕ}

theorem le_iff (x cap : Fin (d+1) → Bool) :
    leCode x cap ↔ toLex x ≤ toLex cap := by
  rw [←not_lt]
  change _ ↔ ¬∃ i : Fin (d+1), (∀ j, j < i → cap j = x j) ∧ cap i < x i
  constructor
  · rintro h ⟨i,eq,lt⟩
    have a := h i (fun j e => (eq j e).symm)
    cases hc : cap i <;> cases hx : x i <;> simp [hc,hx] at lt a
    exact absurd lt (by decide)
  · intro h i eq b
    by_cases a : cap i = true
    · exact a
    · exfalso
      exact h ⟨i,fun j e => (eq j e).symm,by simp [Bool.eq_false_iff.mpr a,b]⟩

abbrev Binary (n A : ℕ) := Fin (degree n A + 1) → Bool

namespace Indexed
variable {S : Type} [Fintype S] [Nonempty S]
set_option maxHeartbeats 1200000

def prepend (b : Bool) (x : Fin d → Bool) : Fin (d+1) → Bool :=
  @Fin.cons d (fun _ => Bool) b x

def word : (d : ℕ) → ℕ → Fin d → Bool
  | 0, _ => Fin.elim0
  | d+1, i => if i < 2^d then prepend false (word d i)
              else prepend true (word d (i-2^d))

theorem low_high (x y : Fin d → Bool) :
    toLex (prepend false x) < toLex (prepend true y) := by
  refine ⟨0,fun i h => ?_,?_⟩
  · exact False.elim (Fin.not_lt_zero _ h)
  · change false < true
    decide

theorem prepend_lt {x y : Fin d → Bool} (b : Bool) (h : toLex x < toLex y) :
    toLex (prepend b x) < toLex (prepend b y) := by
  rcases h with ⟨i,eq,lt⟩
  refine ⟨i.succ,?_,?_⟩
  · intro j
    induction j using Fin.cases with
    | zero => intro; rfl
    | succ j =>
      intro h
      simpa [prepend] using eq j (Fin.succ_lt_succ_iff.mp h)
  · simpa [prepend] using lt

theorem word_lt (d : ℕ) {i j : ℕ} (ij : i < j) (small : j < 2^d) :
    toLex (word d i) < toLex (word d j) := by
  induction d generalizing i j with
  | zero => simp only [pow_zero] at small; omega
  | succ d ih =>
    rw [pow_succ] at small
    rw [word,word]
    split
    · split
      · exact prepend_lt _ (ih ij (by omega))
      · exact low_high _ _
    · split
      · omega
      · exact prepend_lt _ (ih (by omega) (by omega))

def code (n A : ℕ) (size : Fintype.card S ≤ n^A)
    (number : S ≃ Fin (Fintype.card S)) : S ↪ Raw.Binary n A where
  toFun s := word (degree n A+1) (number s).val
  inj' := by
    intro s t e
    have b : Fintype.card S ≤ 2^(degree n A+1) := size.trans Nat.lt_log2_self.le
    apply number.injective
    apply Fin.ext
    rcases lt_trichotomy (number s).val (number t).val with h|h|h
    · exact (ne_of_lt (word_lt _ h ((number t).isLt.trans_le b)) (congrArg toLex e)).elim
    · exact h
    exact (ne_of_lt (word_lt _ h ((number s).isLt.trans_le b)) (congrArg toLex e.symm)).elim

theorem full (x : Fin d → Bool) : ∃ i : Fin (2^d), word d i.val = x := by
  let f : Fin (2^d) → (Fin d → Bool) := fun i => word d i.val
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne_of_lt (word_lt d h j.isLt) (congrArg toLex eq)).elim
    · exact h
    exact (ne_of_lt (word_lt d h i.isLt) (congrArg toLex eq.symm)).elim
  have card : Fintype.card (Fin (2^d)) = Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2 x

def last (n A : ℕ) (S : Type) [Fintype S] : Raw.Binary n A :=
  word (degree n A+1) (Fintype.card S - 1)

theorem valid (size : Fintype.card S ≤ n^A) (number : S ≃ Fin (Fintype.card S)) :
    Raw.Codes (code n A size number) (last n A S) := by
  intro x
  rw [Raw.le_iff]
  have b : Fintype.card S ≤ 2^(degree n A+1) := size.trans Nat.lt_log2_self.le
  have pos : 0 < Fintype.card S := Fintype.card_pos
  constructor
  · rintro ⟨s,rfl⟩
    change toLex (word _ (number s).val) ≤ toLex (word _ (Fintype.card S - 1))
    rcases lt_or_eq_of_le (show (number s).val ≤ Fintype.card S - 1 by omega) with h|h
    · exact (word_lt _ h (by omega)).le
    rw [h]
  · intro h
    obtain ⟨i,rfl⟩ := full x
    have hi : i.val < Fintype.card S := by
      by_contra bad
      exact (word_lt _ (show Fintype.card S - 1 < i.val by omega) i.isLt).not_le h
    let j : Fin (Fintype.card S) := ⟨i.val,hi⟩
    refine ⟨number.symm j,?_⟩
    change word _ (number (number.symm j)).val = _
    rw [number.apply_symm_apply]

end Indexed

def encoding (D : Deck n A) (number : D.S ≃ Fin (Fintype.card D.S)) : D.S ↪ Binary n A :=
  Indexed.code n A D.alphabet number

theorem rank (D : Deck n A) (number : D.S ≃ Fin (Fintype.card D.S)) :
    ∃ cap, Codes (encoding D number) cap :=
  ⟨_,Indexed.valid D.alphabet number⟩

def coded (S : Type) [Fintype S] (number : S ≃ Fin (Fintype.card S)) :
    S ↪ Binary (Fintype.card S) 1 :=
  Indexed.code (Fintype.card S) 1 (by simp) number

/-- A legacy comparison for the unnumbered existential results.
    Actual calls use coded with the supplied order. -/
noncomputable def standard (S : Type) [Fintype S] [Nonempty S] :
    S ↪ Binary (Fintype.card S) 1 := coded S (Fintype.equivFin S)

theorem standard_width (S : Type) [Fintype S] [Nonempty S] :
    (degree (Fintype.card S) 1 + 1) ≤ Fintype.card S := by
  rw [degree,pow_one]
  exact (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le Fintype.card_pos.ne'))


#print axioms rank
end FlowShop.Game.Projection.Bundle.Apply.Raw
