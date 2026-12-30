import JobShop.BoolRound

/-! Expansion of the cleaned PCP clauses and the cyclic transition system (7).
    A literal on v is satisfied when the assignment equals its designated value.
    Terms with zero coefficient are retained. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical

structure Clause (V : Type) where
  width : ℕ
  lower : 1 ≤ width
  upper : width ≤ 3
  name : Fin width → V
  distinct : Function.Injective name
  sign : Fin width → F

variable {V E : Type}

namespace Clause
variable (c : Clause V)

def holds (z : V → F) : Prop := ∃ i, z (c.name i) = c.sign i

def size : ℕ := 3 ^ c.width

theorem size_lower : 3 ≤ c.size :=
  pow_one (3 : ℕ) ▸ (show (3 : ℕ)^1 ≤ 3^c.width from pow_le_pow_right₀ (by decide) c.lower)

theorem size_upper : c.size ≤ 27 :=
  show (3 : ℕ)^c.width ≤ 3^3 from pow_le_pow_right₀ (by decide) c.upper

def factor (x : V × Bool → F) (i : Fin c.width) (j : Fin 3) : F :=
  if j = 2 then c.sign i else x (c.name i, decide (j = 1))

def index : Fin c.size ≃ (Fin c.width → Fin 3) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, size])).symm

def term (x : V × Bool → F) (t : Fin c.size) : F :=
  ∏ i, c.factor x i (c.index t i)

def decode (x : V × Bool → F) (v : V) : F := x (v, false) + x (v, true)

theorem expansion (x : V × Bool → F) :
    ∏ i, (decode x (c.name i) + c.sign i) = ∑ t, c.term x t := by
  calc
    _ = ∏ i, ∑ j : Fin 3, c.factor x i j := by
      refine prod_congr rfl (fun i _ => ?_)
      simp [Fin.sum_univ_three, factor, decode]
    _ = _ := by
      rw [Fintype.prod_sum]
      exact (Fintype.sum_equiv c.index (c.term x)
        (fun a => ∏ i, c.factor x i (a i)) (fun _ => rfl)).symm

theorem holds_iff (x : V × Bool → F) :
    c.holds (decode x) ↔ ∑ t, c.term x t = 0 := by
  rw [← expansion, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, mem_univ i, by rw [h, CharTwo.add_self_eq_zero]⟩
  · rintro ⟨i, _, h⟩
    exact ⟨i, add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)⟩

end Clause

section Cycle
variable {n : ℕ}

theorem rotate_ne (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => omega
  | succ m =>
    intro h
    have he := congrArg Fin.val h
    rw [finRotate_succ_apply, Fin.val_add_one] at he
    split at he
    · subst i
      rw [Fin.val_last] at he
      omega
    · omega

theorem cyclic_sum_zero (f P : Fin n → F)
    (h : ∀ i, P (finRotate n i) = P i + f i) : ∑ i, f i = 0 := by
  have he := Fintype.sum_equiv (finRotate n) (fun i => P i + f i) P (fun i => (h i).symm)
  rw [sum_add_distrib] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

def scan (f : Fin n → F) (a : F) (t : Fin n) : F :=
  a + ∑ j ∈ Iio t, f j

theorem scan_first (f : Fin n → F) (a : F) (h : 0 < n) :
    scan f a ⟨0, h⟩ = a := by
  have h0 : Iio (⟨0, h⟩ : Fin n) = ∅ := by ext i; simp [Fin.lt_def]
  simp [scan, h0]

theorem scan_step (f : Fin n → F) (a : F) (h : ∑ i, f i = 0) (t : Fin n) :
    scan f a (finRotate n t) = scan f a t + f t := by
  unfold scan
  rw [add_assoc, sum_Iio_add_eq_sum_Iic]
  congr 1
  cases n with
  | zero => exact Fin.elim0 t
  | succ m =>
    rw [finRotate_succ_apply]
    by_cases ht : t = Fin.last m
    · subst t
      have e₀ : Iio (Fin.last m + 1) = ∅ := by
        ext i
        simp [Fin.lt_def, Fin.val_add_one]
      have e₁ : Iic (Fin.last m) = univ := by
        ext i
        simp [Fin.le_last]
      rw [e₀, e₁, sum_empty, h]
    · have he : Iio (t+1) = Iic t := by
        ext i
        rw [mem_Iio, mem_Iic, Fin.lt_def, Fin.val_add_one, if_neg ht, Fin.le_def]
        omega
      rw [he]
end Cycle

abbrev Row (φ : E → Clause V) := (e : E) × Fin (φ e).size
abbrev Bit (φ : E → Clause V) := (V × Bool) ⊕ Row φ

variable {φ : E → Clause V}

def shares (z : Bit φ → F) : V × Bool → F := fun u => z (.inl u)

def nextRow (r : Row φ) : Row φ := ⟨r.1, finRotate (φ r.1).size r.2⟩

theorem nextRow_ne (r : Row φ) : nextRow r ≠ r := by
  rcases r with ⟨e, t⟩
  have h := rotate_ne (show 2 ≤ (φ e).size from le_trans (by decide) (φ e).size_lower) t
  simpa [nextRow] using h

def rhs (r : Row φ) (z : Bit φ → F) : F :=
  z (.inr r) + (φ r.1).term (shares z) r.2

def sat (r : Row φ) (z : Bit φ → F) : Prop := z (.inr (nextRow r)) = rhs r z

def complete (φ : E → Clause V) (x : V × Bool → F) (a : E → F) : Bit φ → F
  | .inl u => x u
  | .inr r => scan ((φ r.1).term x) (a r.1) r.2

theorem complete_first (x : V × Bool → F) (a : E → F) (e : E) :
    ∃ t : Fin (φ e).size, t.val = 0 ∧ complete φ x a (.inr ⟨e, t⟩) = a e := by
  have hp : 0 < (φ e).size := lt_of_lt_of_le (by decide) (φ e).size_lower
  exact ⟨⟨0, hp⟩, rfl, scan_first _ _ hp⟩

theorem complete_sat (x : V × Bool → F) (a : E → F) (r : Row φ)
    (h : (φ r.1).holds (Clause.decode x)) : sat r (complete φ x a) :=
  scan_step _ _ (((φ r.1).holds_iff x).mp h) _

theorem row_sound (z : Bit φ → F) (e : E)
    (h : ∀ t, sat ⟨e, t⟩ z) : (φ e).holds (Clause.decode (shares z)) :=
  ((φ e).holds_iff _).mpr (cyclic_sum_zero _ (fun t => z (.inr ⟨e,t⟩)) h)

theorem cyclic_iff (x : V × Bool → F) (a : E → F) (e : E) :
    (∀ t, sat (φ := φ) ⟨e, t⟩ (complete φ x a)) ↔
      (φ e).holds (Clause.decode x) :=
  ⟨row_sound _ _, fun h _ => complete_sat _ _ _ h⟩

theorem card_rows [Fintype E] (φ : E → Clause V) :
    Fintype.card (Row φ) ≤ 27 * Fintype.card E := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : E, 27 := sum_le_sum (fun e _ => by
      rw [Fintype.card_fin]
      exact (φ e).size_upper)
    _ = _ := by simp [mul_comm]

theorem bad_rows [Fintype E] (z : Bit φ → F) :
    (univ.filter fun e => ¬ (φ e).holds (Clause.decode (shares z))).card ≤
    (univ.filter fun r => ¬ sat r z).card := by
  apply card_le_card_of_surjOn (fun r : Row φ => r.1)
  intro e he
  have h := (mem_filter.mp he).2
  have hn : ¬ ∀ t, sat ⟨e,t⟩ z := fun a => h (row_sound _ _ a)
  obtain ⟨t, ht⟩ := not_forall.mp hn
  exact ⟨⟨e,t⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩

theorem bad_rows_gap [Fintype E] {γ : ℝ}
    (no : ∀ a : V → F,
      γ * Fintype.card E ≤ ((univ.filter fun e => ¬ (φ e).holds a).card : ℝ))
    (z : Bit φ → F) :
    γ * Fintype.card E ≤ ((univ.filter fun r => ¬ sat r z).card : ℝ) :=
  (no _).trans (Nat.cast_le.mpr (bad_rows z))

end
end JS.BoolSys


