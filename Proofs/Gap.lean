import Colorable

/-! Section 3.5. Link the two cases for a single matrix, including the
common load, the two thresholds and the finite ratio comparison. -/
namespace FlowShop.Gap
open FlowShop.Balance FlowShop.Independent FlowShop.Colorable

theorem load_bound {f g : Nat → Nat} {m Q : Nat}
    (base : total g m = Q) (pos : 0 < Q)
    (spec : ∀ i, i < m → f i = g i ∨ (g i = 0 ∧ f i = 1)) :
    Q ≤ total f m ∧ total f m < Q+m := by
  have ex : ∃ i, i < m ∧ 0 < g i := by
    apply Classical.byContradiction
    intro h
    have zero : total g m = total (fun _ => 0) m :=
      tot_eq fun i hi => Nat.eq_zero_of_not_pos (fun hg => h ⟨i,hi,hg⟩)
    rw [sum_zero] at zero
    omega
  obtain ⟨i,hi,hg⟩ := ex
  rw [← base]
  constructor
  · exact tot_le fun k hk => by have := spec k hk; omega
  · have lt : total f m < total (fun k => g k + 1) m :=
      strict_total hi (fun k hk => by have := spec k hk; omega)
        (by have := spec i hi; omega)
    rw [sum_add g (fun _ => 1), tot_const, Nat.mul_one] at lt
    exact lt

/-- The principal matrix has both marginals equal to Q, and the remaining
visits are unit or zero. Row and column bounds are consequences. -/
structure Marginals (p : Matrix) (m Q : Nat) where
  main : Matrix
  sums : Balanced main m Q
  cells : ∀ i j, i < m → j < m →
    p i j = main i j ∨ (main i j = 0 ∧ p i j = 1)

theorem near {p : Matrix} {m Q : Nat} (M : Marginals p m Q) (pos : 0 < Q) :
    Near p m Q := by
  intro i hi
  exact ⟨load_bound (M.sums i hi).1 pos (fun j hj => M.cells i j hi hj),
    load_bound (M.sums i hi).2 pos (fun j hj => M.cells j i hj hi)⟩

theorem combined_gap {p : Matrix} {edge : Nat → Nat → Prop} {m V R d A Q : Nat}
    (hr : 3 ≤ R) (rm : R ≤ m) (hd : 8 ≤ d) (hm : m = V*R)
    (hq : Q = (m^2+1)*R) (ha : 1 ≤ A)
    (M : Marginals p m Q) (B : Blocks p edge m V Q) (P : Pattern p edge m V R Q d) :
    let p' := pad p m Q
    (m+1)^2 < Q+m ∧ Q+m < (m+1)^3 ∧ Balanced p' (m+1) (Q+m) ∧
    (Colored edge V A → ∃ C, C < (2*A+1)*Q ∧ Sched p' (m+1) C) ∧
    (Small edge V d → ∀ C, 16*C ≤ d*Q → ¬ Sched p' (m+1) C) := by
  subst Q
  have pos := (size_bounds hr rm).1
  obtain ⟨lo,hi,bal,yesCase,noCase⟩ := balance_gap hr rm (near M (by omega))
  exact ⟨lo,hi,bal,fun c => yesCase A ha (lemma3 B c),
    fun h C hc => noCase C (lemma4 P hd hm (by omega) h hc)⟩

/-- An a/b approximation meeting the displayed threshold separates the
two cases. Its numerator a and denominator b are positive integers. -/
theorem distinguish {p : Matrix} {m A Q d a b out : Nat}
    (ha : 0 < a) (_hb : 0 < b) (ratio : 16*a*(2*A+1) ≤ d*b)
    (feasible : Sched p m out)
    (approximation : ∀ C, Sched p m C → b*out ≤ a*C) :
    ((∃ C, C < (2*A+1)*Q ∧ Sched p m C) → 16*out < d*Q) ∧
    ((∀ C, 16*C ≤ d*Q → ¬ Sched p m C) → d*Q < 16*out) := by
  constructor
  · rintro ⟨C, less, h⟩
    have h1 := Nat.mul_le_mul_left 16 (approximation C h)
    have h2 := Nat.mul_lt_mul_of_pos_left less (Nat.mul_pos (show 0 < 16 by decide) ha)
    have h3 := Nat.mul_le_mul_right Q ratio
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    calc
      b*(16*out) = 16*(b*out) := by ac_rfl
      _ ≤ 16*(a*C) := h1
      _ = 16*a*C := by ac_rfl
      _ < 16*a*((2*A+1)*Q) := h2
      _ = 16*a*(2*A+1)*Q := by ac_rfl
      _ ≤ d*b*Q := h3
      _ = b*(d*Q) := by ac_rfl
  · intro noCase
    exact Nat.lt_of_not_le (fun h => noCase out h feasible)

end FlowShop.Gap
