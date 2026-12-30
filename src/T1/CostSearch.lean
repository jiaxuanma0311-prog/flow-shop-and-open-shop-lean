import T1.Base

/-! Dyadic bisection, counting threshold tests, and first-occurrence
compression of an indexed table. These procedures use only table entries,
comparisons and arithmetic on integers. -/
namespace FinalT1.Cost
open Finset

def bisect (x y : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a, 0)
  | k+1, a =>
      let b := a + 2^k
      let t := bisect x y k (if b*y ≤ x then b else a)
      (t.1, t.2 + 1)

theorem bisect_ok {x y : ℕ} (hy : 0 < y) (k a : ℕ)
    (lo : a ≤ x/y) (hi : x/y < a + 2^k) :
    bisect x y k a = (x/y,k) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hi
    rw [bisect]
    congr 1
    omega
  | succ k ih =>
    rw [pow_succ] at hi
    rw [bisect]
    split
    next left =>
      have mid := (Nat.le_div_iff_mul_le hy).mpr left
      rw [ih _ mid (by omega)]
    next right =>
      have mid := mt (Nat.le_div_iff_mul_le hy).mp right
      rw [ih _ lo (by omega)]

def quotient (s : Shop) (x y : ℕ) := bisect x y (s.q+8) 0

theorem quotient_ok (s : Shop) (x : ℕ) (bound : x ≤ 160*s.m) (y : ℕ) (hy : 0 < y) :
    quotient s x y = (x/y,s.q+8) := by
  apply bisect_ok hy _ _ (Nat.zero_le _)
  have a := Nat.le_pow_clog (by decide : 1 < 2) s.m
  have b := Nat.div_le_self x y
  have c := s.hm
  rw [Shop.q,pow_add,pow_add,pow_one]
  norm_num
  omega

theorem quotient_int (s : Shop) (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ 160*(s.m:ℤ))
    (y : ℕ) (hy : 0 < y) :
    ((quotient s x.toNat y).1:ℤ) = x/(y:ℤ) ∧ (quotient s x.toNat y).2 = s.q+8 := by
  rw [quotient_ok s _ (by omega) y hy]
  simp [Int.toNat_of_nonneg lo]

/-- Number of true predicates among the indices 0, ..., n-1 and
number of comparisons. The dyadic table forms its powers by doubling. -/
def scan (test : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
      let t := scan test n
      (if test n then t.1+1 else t.1,t.2+1)

theorem scan_count {test : ℕ → Bool} {a n : ℕ} (h : ∀ i < n, test i = true ↔ i < a) :
    scan test n = (min n a,n) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih (fun i hi => h i (by omega))]
    dsimp only
    simp only [h n (by omega)]
    split <;> congr 1 <;> omega

theorem q_search (s : Shop) :
    scan (fun i => decide (2^i < s.m)) s.q = (Nat.clog 2 s.m,s.q) := by
  have h (i) (_ : i < s.q) : decide (2^i < s.m) = true ↔ i < Nat.clog 2 s.m := by
    rw [decide_eq_true_eq,←not_le, Nat.le_pow_iff_clog_le (by decide : 1 < 2), not_le]
  rw [scan_count h,min_eq_right (by unfold Shop.q; omega)]

/-- An ordered-pair pass marks every duplicate of a non-null record.
Nullable rows cover inactive levels in the rectangular candidate table. -/
def reps {I K : Type} [LinearOrder I] (a : Finset I) (key : I → K)
    [DecidableEq K] : Finset I :=
  a.filter fun i => ∀ j ∈ a, key j = key i → i ≤ j

theorem compact {I K : Type} [LinearOrder I] (a : Finset I) (key : I → K)
    [DecidableEq K] :
    (reps a key).image key = a.image key ∧ Set.InjOn key (reps a key) := by
  constructor
  · apply Subset.antisymm (image_subset_image (filter_subset _ _))
    intro k hk
    obtain ⟨i,hi,eq⟩ := mem_image.mp hk
    let t := a.filter fun j => key j = k
    have ne : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
    obtain ⟨ha,he⟩ := mem_filter.mp (min'_mem t ne)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ha, fun j hj hjk =>
      min'_le t j (mem_filter.mpr ⟨hj,hjk.trans he⟩)⟩, he⟩
  · intro i hi j hj h
    obtain ⟨ai,ki⟩ := mem_filter.mp hi
    obtain ⟨aj,kj⟩ := mem_filter.mp hj
    exact le_antisymm (ki j aj h.symm) (kj i ai h)

theorem compact_card {I K : Type} [LinearOrder I] (a : Finset I) (key : I → K)
    [DecidableEq K] : (reps a key).card = (a.image key).card := by
  obtain ⟨u,v⟩ := compact a key
  rw [← u, card_image_of_injOn v]

end FinalT1.Cost

