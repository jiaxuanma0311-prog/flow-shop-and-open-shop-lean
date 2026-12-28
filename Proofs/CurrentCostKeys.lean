import CurrentCostRows
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- Binary packing uses only doubling and addition. Comparing these exact
    integers costs one comparison in the arithmetic model. The same order of
    items is used for all keys. No bit extraction operation is needed. -/
def pack (b : I → Bool) : List I → ℕ × ℕ
  | [] => (0,0)
  | i :: l =>
    let t := pack b l
    (2*t.1 + if b i then 1 else 0,t.2+2)

omit [Fintype I] [DecidableEq I] in
theorem pack_work (b : I → Bool) (l : List I) : (pack b l).2 = 2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [pack,List.length_cons,ih]; omega

omit [Fintype I] [DecidableEq I] in
theorem pack_eq {b c : I → Bool} {l : List I}
    (h : (pack b l).1 = (pack c l).1) : ∀ i ∈ l, b i = c i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [pack] at h
    have eq : b a = c a ∧ (pack b l).1 = (pack c l).1 := by
      cases e : b a <;> cases g : c a <;> simp [e,g] at h ⊢ <;> omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact eq.1
    exact ih eq.2 i mem

def key (r : Finset I) := (pack (fun i => decide (i ∈ r)) univ.toList).1

theorem key_injective : Function.Injective (key (I:=I)) := by
  intro r t h
  ext i
  have e := pack_eq (b:=fun j => decide (j ∈ r)) (c:=fun j => decide (j ∈ t))
    (l:=univ.toList) h i (by simp)
  simpa using e

variable (u : Blocks I C) (x : I → ℤ) (j : ℕ)

/-- A source is one active (interval,machine,depth) record. -/
def sources (u : Blocks I C) (j : ℕ) :=
  univ.sigma fun i => if u.e i ≤ j then
    (u.machines i) ×ˢ range (j-u.e i+1) else ∅

abbrev Source (I : Type) := Σ _ : I, ℕ × ℕ

def support (t : Source I) := hitRow u x t.1 t.2

omit [DecidableEq C] in
theorem rows_exact :
    (sources u j).image (support u x) = rows (actual u j x) := by
  ext r
  constructor
  · intro h
    obtain ⟨⟨i,v⟩,m,rfl⟩ := mem_image.mp h
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    have p := (mem_sigma.mp m).2
    simp only [actual,support] at p ⊢
    split at p
    next h => rw [if_pos h]; exact mem_image_of_mem _ p
    · simp at p
  · intro h
    obtain ⟨i,_,m⟩ := mem_biUnion.mp h
    simp only [actual] at m
    split at m
    next yes =>
      obtain ⟨v,p,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨⟨i,v⟩,mem_sigma.mpr ⟨mem_univ _, by
        change v ∈ (if u.e i ≤ j then (u.machines i) ×ˢ range (j-u.e i+1) else ∅)
        rw [if_pos yes]; exact p⟩,rfl⟩
    · simp at m

omit [DecidableEq C] [DecidableEq I] in
theorem sources_le :
    (sources u j).card ≤ (∑ i, (u.machines i).card)*(j+1) := by
  rw [sources,card_sigma,sum_mul]
  apply sum_le_sum
  intro i _
  split
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (by omega)
  simp

omit [DecidableEq C] in
theorem membership {r : Finset I} (h : r ∈ rows (actual u j x)) (i : I) :
    r ∈ (actual u j x).cells i ↔ i ∈ r := by
  refine ⟨fun t => (row_self t).1,?_⟩
  rw [← rows_exact] at h
  obtain ⟨⟨b,l,d⟩,m,rfl⟩ := mem_image.mp h
  have k := (mem_sigma.mp m).2
  simp only at k
  split at k
  next act =>
    have span := mem_range.mp (mem_product.mp k).2
    intro t
    obtain ⟨hit,same,cell⟩ := (mem_filter.mp t).2
    change u.e i = u.e b at same
    change x i / (2^d * 2^(u.e b)) = x b / (2^d * 2^(u.e b)) at cell
    simp only [actual,if_pos (same.le.trans act)]
    refine mem_image.mpr ⟨(l,d),mem_product.mpr ⟨hit,mem_range.mpr (by omega)⟩,?_⟩
    simp only [support,hitRow,same,cell]
  · simp at k

/-- Initialize the dense rectangle with zeroes and scatter one value
    for each true bit of each representative support. A write has the
    exact value of the original matrix, irrespective of row order. -/
theorem scatter {r : Finset I} (h : r ∈ rows (actual u j x))
    (good : Legal (actual u j x)) (i : I) (b : i ∈ r) :
    matrix (actual u j x) r (u.block j i) = value (actual u j x) i := by
  let a := actual u j x
  have used : occurs a r (u.block j i) i := ⟨rfl,(membership _ _ _ h i).mpr b⟩
  unfold matrix
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact if_pos used
  · intro t _ ne
    exact if_neg fun g => ne (good.unique _ _ _ _ g used)

theorem untouched {r : Finset I} (h : r ∈ rows (actual u j x))
    (b : C) (no : ∀ i ∈ r, u.block j i ≠ b) :
    matrix (actual u j x) r b = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg fun g => no i ((membership _ _ _ h i).mp g.2) g.1

end
end CurrentUpper.Charged

