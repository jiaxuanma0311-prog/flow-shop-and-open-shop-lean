import UpperCombine
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod

namespace CurrentUpper
open Finset
noncomputable section

/-- One item per interval.  e is the exponent of its nominal length.
    block j i gives the block containing i in round 2^j. -/
structure Blocks (I C : Type) where
  machines : I → Finset ℕ
  e : I → ℕ
  c : I → ℝ
  block : ℕ → I → C

variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- Rows may be represented by the sets of intervals they hit.
    Identical sets give identical row vectors, so one copy suffices. -/
def supportAt (u : Blocks I C) (x : I → ℤ) (m a d : ℕ) (z : ℤ) : Finset I :=
  univ.filter fun i => m ∈ u.machines i ∧ u.e i = a ∧ x i / (2^d * 2^a) = z

def hitRow (u : Blocks I C) (x : I → ℤ) (i : I) (v : ℕ × ℕ) : Finset I :=
  supportAt u x v.1 (u.e i) v.2 (x i / (2^v.2*2^(u.e i)))

def actual (u : Blocks I C) (j : ℕ) (x : I → ℤ) : Layout I (Finset I) C where
  col := u.block j
  depth := fun i => j - u.e i
  coeff := u.c
  width := fun i => if u.e i ≤ j then (u.machines i).card else 0
  cells := fun i => if u.e i ≤ j then
    ((u.machines i) ×ˢ range (j - u.e i + 1)).image (hitRow u x i) else ∅

omit [DecidableEq C] in
theorem row_self {u : Blocks I C} {j : ℕ} {x : I → ℤ} {i : I} {r : Finset I}
    (h : r ∈ (actual u j x).cells i) :
    i ∈ r ∧ ∃ m ∈ u.machines i, ∀ t ∈ r, m ∈ u.machines t := by
  simp only [actual] at h
  split at h
  · obtain ⟨⟨m,d⟩,mem,rfl⟩ := mem_image.mp h
    have found := (mem_product.mp mem).1
    refine ⟨?_,m,found,?_⟩
    · simp [hitRow,supportAt,found]
    intro t ht
    exact (mem_filter.mp ht).2.1
  · simp at h

omit [DecidableEq C] in
theorem actual_index (u : Blocks I C) (j : ℕ) (x : I → ℤ) (m a : ℕ) (ha : a ≤ j) :
    Indexed (actual u j x) (fun i => m ∈ u.machines i ∧ u.e i = a) x (2^a) (j-a) := by
  refine ⟨fun i h => by simp [actual,h.2],?_⟩
  intro d hd z inside _
  refine ⟨supportAt u x m a d z,?_⟩
  have inside_eq (i : I) : inside i ↔ i ∈ supportAt u x m a d z := by
    have pos : 0 < (2:ℤ)^d * 2^a := by positivity
    simp only [inside, supportAt,mem_filter,mem_univ,true_and]
    rw [show x i / (2^d*2^a) = z ↔
        z ≤ x i / (2^d*2^a) ∧ x i / (2^d*2^a) < z+1 by omega,
        Int.le_ediv_iff_mul_le pos,Int.ediv_lt_iff_lt_mul pos]
    exact and_assoc
  intro i
  rw [inside_eq]
  refine ⟨fun h => (row_self h).1,?_⟩
  intro h
  obtain ⟨hm,he,cell⟩ := (mem_filter.mp h).2
  simp only [actual,if_pos (show u.e i ≤ j by omega)]
  apply mem_image.mpr
  refine ⟨(m,d),mem_product.mpr ⟨hm,mem_range.mpr (by omega)⟩,?_⟩
  simp only [hitRow,he,cell]

structure Partition (u : Blocks I C) (q : ℕ) : Prop where
  disjoint : ∀ j < q, ∀ i t, u.block j i = u.block j t →
    ∀ m ∈ u.machines i, m ∈ u.machines t → i = t
  cap : ∀ i, (u.machines i).card * (u.c i)^2 ≤ (1:ℝ)
  budget : ∀ j < q, ∀ b, (∑ i, if u.block j i = b then atScale (u.e i) j else 0) ≤ 1

theorem actual_legal {u : Blocks I C} {q j : ℕ} (p : Partition u q)
    (hj : j < q) (x : I → ℤ) : Legal (actual u j x) := by
  constructor
  · intro r b i t hi ht
    obtain ⟨_,m,hm,others⟩ := row_self hi.2
    exact p.disjoint j hj i t (hi.1.trans ht.1.symm) m hm (others t (row_self ht.2).1)
  · intro i
    simp only [actual]
    split
    · refine card_image_le.trans ?_
      rw [card_product,card_range,mul_comm]
    · simp
  · intro i
    simp only [actual]
    split
    · exact p.cap i
    · simp
  · intro b
    apply le_trans _ (p.budget j hj b)
    apply sum_le_sum
    intro i _
    simp only [actual,atScale]
    by_cases h : u.e i ≤ j
    · simp only [if_pos h]
      split_ifs <;> first | exact le_rfl | (exfalso; tauto) | (unfold chargeWeight; positivity)
    · simp [h]


/-- One schedule of shifts, with a guarantee for every batch of every machine.
    Inputs are the fixed partition, machine-incidence sets, nominal scales,
    real coefficients and the initial positions. -/
theorem all_machines [Fintype C] (li : Balancer) {u : Blocks I C} {q : ℕ}
    (p : Partition u q) (x₀ : I → ℤ) (nonneg : ∀ i, 0 ≤ u.c i)
    (total : ∀ m, (∑ i, if m ∈ u.machines i then (2:ℝ)^(u.e i) * u.c i else 0) ≤ 2^q) :
    ∃ (x : ℕ → I → ℤ) (s : ℕ → C → Bool), x q = x₀ ∧ Run q (actual u) x s ∧
    ∀ m a, a ≤ q → ∀ z : ℤ,
      (∑ i, if x a i / 2^a = z then
        (if m ∈ u.machines i ∧ u.e i = a then u.c i else 0) else 0) ≤ 7129 := by
  obtain ⟨x,s,h,run⟩ := cascade li (actual u) q (fun _ hj => actual_legal p hj) x₀
  refine ⟨x,s,h,run,?_⟩
  intro m a ha z
  let sel := fun i => m ∈ u.machines i ∧ u.e i = a
  have htotal : (∑ i, if sel i then u.c i else 0) ≤ 2^(q-a) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
    rw [←pow_add, Nat.add_sub_of_le ha, mul_sum]
    apply le_trans _ (total m)
    apply sum_le_sum
    intro i _
    by_cases hsel : sel i
    · simp only [if_pos hsel, if_pos hsel.1,hsel.2]
      exact le_rfl
    · rw [if_neg hsel,mul_zero]
      split
      · exact mul_nonneg (by positivity) (nonneg i)
      · exact le_rfl
  exact run_bound ha run sel u.c nonneg htotal
    (fun j hj _ => ⟨rfl, actual_index u j _ m a hj⟩) z


omit [DecidableEq C] in
theorem run_nonnegative {u : Blocks I C} {q : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q (actual u) x s) (i : I) (start : 0 ≤ x q i) (j : ℕ) (hj : j ≤ q) :
    0 ≤ x j i := by
  induction hj using Nat.decreasingInduction with
  | self => exact start
  | of_succ j hj ih =>
    rw [(run j hj).2,shift]
    apply add_nonneg ih
    split <;> first | exact le_rfl | positivity

omit [DecidableEq C] in
theorem run_moving {u : Blocks I C} {q : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q (actual u) x s) (i : I) (start : 0 ≤ x q i) :
    Moving (fun j => (x j i).toNat) (fun j => s j (u.block j i)) q := by
  intro j hj
  have pos := run_nonnegative run i start (j+1) hj
  simp only [(run j hj).2,shift,actual]
  split
  · have ord : 0 ≤ (2:ℤ)^j := by positivity
    have coe : ((2^j:ℕ):ℤ) = (2:ℤ)^j := by norm_cast
    omega
  · simp

omit [DecidableEq C] in
theorem labels_in_run {u : Blocks I C} {q : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q (actual u) x s) (i t : I) (start : 0 ≤ x q i) (later : 0 ≤ x q t)
    (gap : ℕ → Bool) (mark : ∀ j < q, u.block j i ≠ u.block j t → gap j = true)
    (hi : u.e i < q) (ht : u.e t < q)
    (spaced : (x q i).toNat + 2 * 2^(u.e t) + reserve gap q ≤ (x q t).toNat) :
    label (fun j => (x j i).toNat) (u.e i) < label (fun j => (x j t).toNat) (u.e t) := by
  apply increasing_labels (run_moving run i start) (run_moving run t later) gap _ hi ht spaced
  intro j hj h
  exact mark j hj (fun eq => h (congrArg (s j) eq))

end
end CurrentUpper
