import JobShop.BoolGap

/-! Cleaning a bounded-occurrence PCP instance. Clause indices retain
    multiplicity, whereas the literals within each clause form a set. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
variable {V E : Type}

structure Raw (V : Type) where
  width : ℕ
  upper : width ≤ 3
  lit : Fin width → (V × F)

namespace Raw
variable (c : Raw V)
def holds (z : V → F) : Prop := ∃ i, z (c.lit i).1 = (c.lit i).2
def taut : Prop :=
  ∃ i j, (c.lit i).1 = (c.lit j).1 ∧ (c.lit i).2 ≠ (c.lit j).2

theorem taut_holds (h : c.taut) (z : V → F) : c.holds z := by
  obtain ⟨i,j,he,hn⟩ := h
  have h2 : ∀ a b t : F, a ≠ b → t = a ∨ t = b := by decide
  rcases h2 _ _ (z (c.lit i).1) hn with hi|hj
  · exact ⟨i,hi⟩
  · exact ⟨j, by rwa [← he]⟩

theorem empty (h : c.width = 0) (z : V → F) : ¬c.holds z := by
  rintro ⟨i,_⟩
  have hi := i.isLt
  omega

def literals := (univ.image c.lit : Finset (V × F))

theorem lit_mem (u : V × F) : u ∈ c.literals ↔ ∃ i, c.lit i = u := by simp [literals]

theorem lit_card (h : 0 < c.width) : c.literals.card ∈ Icc 1 3 := by
  refine mem_Icc.mpr ⟨card_pos.mpr ⟨_, (c.lit_mem _).mpr ⟨⟨0,h⟩,rfl⟩⟩, ?_⟩
  exact card_image_le.trans (by simpa using c.upper)

def letter : Fin c.literals.card ≃ ↥c.literals :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe c.literals)).symm

theorem letter_to_lit (i : Fin c.literals.card) :
    ∃ j, c.lit j = (c.letter i).val :=
  (c.lit_mem _).mp (c.letter i).property

theorem lit_to_letter (i : Fin c.width) :
    ∃ j, (c.letter j).val = c.lit i := by
  let u : ↥c.literals := ⟨c.lit i, (c.lit_mem _).mpr ⟨i,rfl⟩⟩
  exact ⟨c.letter.symm u, by rw [Equiv.apply_symm_apply]⟩

theorem distinct (h : ¬c.taut) :
    Function.Injective (fun i => (c.letter i).val.1) := by
  intro i j he
  obtain ⟨a,ha⟩ := c.letter_to_lit i
  obtain ⟨b,hb⟩ := c.letter_to_lit j
  apply c.letter.injective
  apply Subtype.ext
  apply Prod.ext he
  by_contra hn
  exact h ⟨a,b,by rwa [ha,hb],by rwa [ha,hb]⟩

variable {ψ : E → Raw V}
abbrev Kept (ψ : E → Raw V) := {e : E // ¬ (ψ e).taut}
abbrev Active (ψ : E → Raw V) :=
  {v : V // ∃ e : Kept ψ, ∃ i, ((ψ e.val).lit i).1 = v}

def clean (ψ : E → Raw V) (hn : ∀ e, 0 < (ψ e).width)
    (e : Kept ψ) : Clause (Active ψ) where
  width := (ψ e.val).literals.card
  lower := (mem_Icc.mp ((ψ e.val).lit_card (hn e.val))).1
  upper := (mem_Icc.mp ((ψ e.val).lit_card (hn e.val))).2
  name := fun i => ⟨((ψ e.val).letter i).val.1, e, by
    obtain ⟨j,hj⟩ := (ψ e.val).letter_to_lit i
    exact ⟨j,congrArg Prod.fst hj⟩⟩
  sign := fun i => ((ψ e.val).letter i).val.2
  distinct := fun _ _ h => (ψ e.val).distinct e.property (congrArg Subtype.val h)

variable (hn : ∀ e, 0 < (ψ e).width)

theorem cover (v : Active ψ) : ∃ e i, (clean ψ hn e).name i = v := by
  obtain ⟨e,i,hi⟩ := v.property
  obtain ⟨j,hj⟩ := (ψ e.val).lit_to_letter i
  exact ⟨e,j,Subtype.ext ((congrArg Prod.fst hj).trans hi)⟩

def restrict (ψ : E → Raw V) (z : V → F) (v : Active ψ) : F := z v.val

def extend (ψ : E → Raw V) (z : Active ψ → F) (v : V) : F :=
  if h : ∃ e : Kept ψ, ∃ i, ((ψ e.val).lit i).1 = v then z ⟨v,h⟩ else 0

theorem restrict_extend (z : Active ψ → F) : restrict ψ (extend ψ z) = z := by
  funext v
  simp [restrict,extend,v.property]

theorem clean_iff (e : Kept ψ) (z : V → F) :
    (clean ψ hn e).holds (restrict ψ z) ↔ (ψ e.val).holds z := by
  change (∃ i, z ((ψ e.val).letter i).val.1 = ((ψ e.val).letter i).val.2) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (ψ e.val).letter_to_lit i
    exact ⟨j, by rwa [hj]⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (ψ e.val).lit_to_letter i
    exact ⟨j, by rwa [hj]⟩

theorem preserves_sat :
    (∃ z, ∀ e, (clean ψ hn e).holds z) ↔ (∃ z, ∀ e, (ψ e).holds z) := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨extend ψ z, fun e => ?_⟩
    by_cases h : (ψ e).taut
    · exact (ψ e).taut_holds h _
    · have ht := clean_iff hn (⟨e,h⟩ : Kept ψ) (extend ψ z)
      rw [restrict_extend] at ht
      exact ht.mp (hz _)
  · rintro ⟨z,hz⟩
    exact ⟨restrict ψ z, fun e => (clean_iff hn e z).mpr (hz _)⟩

variable [Fintype E]

theorem card_kept (ψ : E → Raw V) : Fintype.card (Kept ψ) ≤ Fintype.card E :=
  Fintype.card_subtype_le _

theorem preserves_occ {Δ : ℕ}
    (h : ∀ v : V, (univ.filter fun e => ∃ i, ((ψ e).lit i).1 = v).card ≤ Δ) :
    OccBound (clean ψ hn) Δ := by
  letI : DecidableEq (Active ψ) := fun _ _ => Classical.propDecidable _
  intro v
  apply le_trans _ (h v.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro e he
  obtain ⟨i,hi⟩ := (mem_filter.mp he).2
  obtain ⟨j,hj⟩ := (ψ e.val).letter_to_lit i
  exact mem_filter.mpr ⟨mem_univ _,j,(congrArg Prod.fst hj).trans (congrArg Subtype.val hi)⟩

theorem preserves_gap {γ : ℝ} (hγ : 0 ≤ γ)
    (no : ∀ z, γ * Fintype.card E ≤
      ((univ.filter fun e => ¬(ψ e).holds z).card : ℝ)) : Gap (clean ψ hn) γ := by
  intro z
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_kept ψ)) hγ).trans
  apply (no (extend ψ z)).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn Subtype.val
  intro e he
  have h := (mem_filter.mp he).2
  have ht : ¬ (ψ e).taut := fun ht => h ((ψ e).taut_holds ht _)
  refine ⟨⟨e,ht⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  have he' := clean_iff hn (⟨e,ht⟩ : Kept ψ) (extend ψ z)
  rw [restrict_extend] at he'
  exact fun hh => h (he'.mp hh)

end Raw
end
end JS.BoolSys

