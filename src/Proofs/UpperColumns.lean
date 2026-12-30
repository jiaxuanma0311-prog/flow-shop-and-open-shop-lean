import UpperPositions

namespace CurrentUpper
open Finset
noncomputable section

/-- The vector balancing theorem is the external input. -/
def Balancer : Prop := ∀ (R C : Type) [Fintype R] [Fintype C] (a : R → C → ℝ),
  (∀ j, ∑ r, (a r j)^2 ≤ 1) →
  ∃ s : C → Bool, ∀ r, |∑ j, if s j then a r j else -a r j| ≤ 99

/-- A row label identifies machine, nominal length and dyadic cell.
    cells i lists the rows occupied by interval i, across all its machines.
    A zero-width entry denotes an interval inactive at this scale. -/
structure Layout (I R C : Type) where
  col : I → C
  depth : I → ℕ
  coeff : I → ℝ
  width : I → ℕ
  cells : I → Finset R

variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def value (a : Layout I R C) (i : I) : ℝ :=
  (3/5:ℝ)^(a.depth i) * a.coeff i

def occurs (a : Layout I R C) (r : R) (j : C) (i : I) :=
  a.col i = j ∧ r ∈ a.cells i

instance (a : Layout I R C) (r : R) (j : C) (i : I) :
    Decidable (occurs a r j i) := by unfold occurs; infer_instance

def matrix (a : Layout I R C) (r : R) (j : C) :=
  ∑ i, if occurs a r j i then value a i else 0

structure Legal (a : Layout I R C) : Prop where
  unique : ∀ r j i k, occurs a r j i → occurs a r j k → i = k
  size : ∀ i, (a.cells i).card ≤ (a.depth i+1) * a.width i
  short : ∀ i, (a.width i : ℝ) * (a.coeff i)^2 ≤ 1
  budget : ∀ j, (∑ i, if a.col i = j ∧ 0 < a.width i then chargeWeight (a.depth i) else 0) ≤ 1

omit [Fintype R] [Fintype C] in
theorem square_expansion {a : Layout I R C} (h : Legal a) (r : R) (j : C) :
    (matrix a r j)^2 = ∑ i, if occurs a r j i then (value a i)^2 else 0 := by
  unfold matrix
  by_cases hit : ∃ i, occurs a r j i
  · obtain ⟨i,hi⟩ := hit
    have no (k : I) (_ : k ∈ univ) (ne : k ≠ i) : ¬ occurs a r j k :=
      fun hk => ne (h.unique _ _ _ _ hk hi)
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k hk ne => if_neg (no k hk ne)),
        sum_eq_single_of_mem i (mem_univ _) (fun k hk ne => if_neg (no k hk ne))]
    simp [hi]
  · push_neg at hit
    simp [hit]

omit [Fintype C] in
theorem amount {a : Layout I R C} (h : Legal a) (i : I) (j : C) :
    (∑ r, if occurs a r j i then (value a i)^2 else 0) ≤
      if a.col i = j ∧ 0 < a.width i then chargeWeight (a.depth i) else 0 := by
  by_cases good : a.col i = j
  · have total :
        (∑ r, if occurs a r j i then (value a i)^2 else 0) =
        ((a.cells i).card:ℝ) * (value a i)^2 := by
      simp only [occurs,good,true_and]
      rw [←sum_filter]
      have yes : univ.filter (fun r => r ∈ a.cells i) = a.cells i := by ext;simp
      rw [yes,sum_const,nsmul_eq_mul]
    rw [total]
    by_cases active : 0 < a.width i
    · rw [if_pos ⟨good,active⟩]
      have amount : ((a.cells i).card:ℝ) ≤ ((a.depth i:ℝ)+1) * a.width i := by
        exact_mod_cast h.size i
      have pos : 0 ≤ chargeWeight (a.depth i) := by unfold chargeWeight; positivity
      calc
        _ ≤ (((a.depth i:ℝ)+1) * a.width i) * (value a i)^2 :=
          mul_le_mul_of_nonneg_right amount (sq_nonneg _)
        _ = chargeWeight (a.depth i) * ((a.width i:ℝ)*(a.coeff i)^2) := by
          unfold value chargeWeight
          ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (h.short i) pos
    · have z : a.width i = 0 := by omega
      have b := h.size i
      rw [z,mul_zero] at b
      simp [Nat.eq_zero_of_le_zero b,z]
  · simp [occurs, good]

omit [Fintype C] in
theorem column_energy {a : Layout I R C} (h : Legal a) (j : C) :
    ∑ r, (matrix a r j)^2 ≤ 1 := by
  simp_rw [square_expansion h]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => amount h i j)).trans (h.budget j)

def Balanced (a : Layout I R C) (s : C → Bool) :=
  ∀ r, |∑ i, if r ∈ a.cells i then signed (value a) (fun k => s (a.col k)) i else 0| ≤ 99

theorem one_signing {a : Layout I R C} (li : Balancer) (h : Legal a) :
    ∃ s : C → Bool, Balanced a s := by
  obtain ⟨s,hs⟩ := li R C (matrix a) (column_energy h)
  refine ⟨s,?_⟩
  intro r
  have eq : (∑ j, if s j then matrix a r j else -matrix a r j) =
      ∑ i, if r ∈ a.cells i then signed (value a) (fun k => s (a.col k)) i else 0 := by
    let f (j : C) (i : I) := if occurs a r j i then (if s j then value a i else -value a i) else 0
    have col (j : C) :
        (if s j then matrix a r j else -matrix a r j) = ∑ i, f j i := by
      cases t : s j
      · simp only [matrix,f,t,Bool.false_eq_true, if_false,←sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        split <;> simp
      · simp [matrix,f,t]
    simp_rw [col]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (a.col i) (mem_univ _) (by
      intro j _ ne
      exact if_neg (show ¬occurs a r j i from fun he => ne he.1.symm))]
    simp [f,occurs,signed]
  rw [← eq]
  exact hs r

/-- Indexing of the rows hit by a fixed machine and nominal class. -/
def Indexed (a : Layout I R C) (active : I → Prop)
    (x : I → ℤ) (p : ℤ) (d : ℕ) :=
  (∀ i, active i → a.depth i = d) ∧
  ∀ e ≤ d, ∀ z : ℤ,
    let inside := fun i => active i ∧ z*(2^e*p) ≤ x i ∧ x i < (z+1)*(2^e*p)
    (∃ i, inside i) → ∃ r, ∀ i, r ∈ a.cells i ↔ inside i

omit [Fintype C] [Fintype R] [DecidableEq C] in
theorem signed_rows {a : Layout I R C} {s : C → Bool} {active : I → Prop}
    [DecidablePred active] {x : I → ℤ} {p : ℤ} {d : ℕ}
    (b : Balanced a s) (ind : Indexed a active x p d) :
    SignedRows (fun i => if active i then a.coeff i else 0)
      x (fun i => s (a.col i)) p d := by
  intro e he z
  unfold mass
  rw [mul_sum]
  let inside := fun i => active i ∧ z*(2^e*p) ≤ x i ∧ x i < (z+1)*(2^e*p)
  by_cases touch : ∃ i, inside i
  · obtain ⟨r,mem⟩ := ind.2 e he z touch
    apply le_trans _ (b r)
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases act : active i
    · have dep := ind.1 i act
      simp only [mem, act, true_and, signed, if_true, value, dep]
      split_ifs <;> ring
    · simp [mem, act, signed]
  · have zero : ∀ i, z*(2^e*p) ≤ x i ∧ x i < (z+1)*(2^e*p) → ¬active i :=
      fun i u h => touch ⟨i,h,u⟩
    rw [sum_eq_zero]
    · norm_num
    intro i _
    split
    next h => simp [signed, zero i h]
    next => simp

end
end CurrentUpper
