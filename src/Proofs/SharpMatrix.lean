import SharpRounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
open Finset

namespace SharpFlow
/-- Zero-based exponent e is P-a in the paper. -/
def work (m n e : ℕ) := (n*m+1)*4^e+1
def volume (m n P : ℕ) := (n*m+1)*4^P

structure Routes (m n P : ℕ) where
  owner : ℕ → ℕ
  exponent : ℕ → ℕ
  hp : 0 < P
  hn : 2 ≤ n
  valid : ∀ i, i < m → owner i < n ∧ exponent i < P
  visits : ∀ j, j < n → ∃ i, i < m ∧ owner i = j
  first : ∀ e, e < P → ∃ j, j < n ∧ ∃ f : ℕ → ℕ,
    Set.InjOn f ↑(range (4^(P-e))) ∧
    ∀ t, t < 4^(P-e) → f t < m ∧ owner (f t) = j ∧ exponent (f t) = e

def height (p : Grid) (m n : ℕ) :=
  ((range m ×ˢ range n).image (fun x => p x.1 x.2)).card

/-- An operation is long iff some operation of the same job is shorter. -/
def longs (p : Grid) (m j : ℕ) :=
  (range m).filter (fun i => ∃ k ∈ range m, p k j < p i j)

def variation (p : Grid) (m n : ℕ) := (range n).sup fun j => (longs p m j).card

theorem work_gt (m n e : ℕ) : 1 < work m n e := by
  have h := Nat.mul_pos (Nat.succ_pos (n*m)) (Nat.pow_pos (n:=e) (by decide : 0 < 4))
  exact Nat.succ_lt_succ h

theorem work_injective (m n : ℕ) : Function.Injective (work m n) := by
  have strict : StrictMono (work m n) := by
    intro i j h
    exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide) h) (Nat.succ_pos _))
  exact strict.injective

namespace Routes
variable {m n P : ℕ} (a : Routes m n P)
def matrix (i j : ℕ) : ℕ :=
  if a.owner i = j then work m n (a.exponent i) else 1

theorem unit_witness (j : ℕ) : ∃ i, i < m ∧ a.matrix i j = 1 := by
  have hn := a.hn
  obtain ⟨k,hk,ne⟩ : ∃ k, k < n ∧ k ≠ j := by
    by_cases h : j = 0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,Ne.symm h⟩
  obtain ⟨i,hi,eq⟩ := a.visits k hk
  exact ⟨i,hi,if_neg (by omega)⟩

theorem n_le (a : Routes m n P) : n ≤ m := by
  have sub : range n ⊆ (range m).image a.owner := by
    intro j hj
    obtain ⟨i,hi,eq⟩ := a.visits j (mem_range.mp hj)
    exact mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩
  simpa using (card_le_card sub).trans card_image_le

theorem height_eq : height a.matrix m n = P+1 := by
  have he : (range m ×ˢ range n).image (fun x => a.matrix x.1 x.2) =
      insert 1 ((range P).image (work m n)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hp
      change a.matrix i j ∈ _
      have h := (a.valid i (mem_range.mp (mem_product.mp ij).1)).2
      unfold matrix
      split
      · exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_range.mpr h,rfl⟩)
      · exact mem_insert_self _ _
    · intro hp
      rcases mem_insert.mp hp with eq | hx
      · obtain ⟨i,hi,h⟩ := a.unit_witness 0
        have hn := a.hn
        exact mem_image.mpr ⟨(i,0),mem_product.mpr ⟨mem_range.mpr hi,
          mem_range.mpr (by change 0 < n; omega)⟩,h.trans eq.symm⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        obtain ⟨j,hj,f,_,hf⟩ := a.first e (mem_range.mp he)
        obtain ⟨hi,ho,hp⟩ := hf 0 (Nat.pow_pos (by decide))
        refine mem_image.mpr ⟨(f 0,j), mem_product.mpr
          ⟨mem_range.mpr hi,mem_range.mpr hj⟩, ?_⟩
        change a.matrix (f 0) j = work m n e
        simp [matrix,ho,hp]
  have absent : 1 ∉ (range P).image (work m n) := by
    intro h
    obtain ⟨e,_,he⟩ := mem_image.mp h
    have := work_gt m n e
    omega
  unfold height
  rw [he,card_insert_of_not_mem absent,card_image_of_injective _ (work_injective m n),card_range]

theorem variation_bounds : 4^P ≤ variation a.matrix m n ∧ variation a.matrix m n ≤ m := by
  constructor
  · obtain ⟨j,hj,f,inj,hf⟩ := a.first 0 a.hp
    obtain ⟨k,hk,one⟩ := a.unit_witness j
    have sub : (range (4^(P-0))).image f ⊆ longs a.matrix m j := by
      intro i h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨hi,ho,_⟩ := hf t (mem_range.mp ht)
      refine mem_filter.mpr ⟨mem_range.mpr hi,k,mem_range.mpr hk,?_⟩
      rw [one,matrix,if_pos ho]
      exact work_gt _ _ _
    have hx := card_le_card sub
    rw [card_image_iff.mpr inj,card_range, Nat.sub_zero] at hx
    exact le_sup_of_le (mem_range.mpr hj) hx
  · unfold variation
    apply Finset.sup_le
    intro j _
    exact (card_le_card (show longs a.matrix m j ⊆ range m from filter_subset _ _)).trans
      (card_range m).le

theorem restricted (i : ℕ) (hi : i < m) :
    (∃! j, j < n ∧ 1 < a.matrix i j) ∧
    ∀ j, 1 ≤ a.matrix i j ∧ a.matrix i j ≤ (m^2+1)*m+1 := by
  obtain ⟨own,level⟩ := a.valid i hi
  constructor
  · refine ⟨a.owner i,⟨own,?_⟩,?_⟩
    · rw [matrix,if_pos rfl]
      exact work_gt _ _ _
    · intro j hj
      by_contra h
      have := hj.2
      rw [matrix,if_neg (Ne.symm h)] at this
      omega
  · intro j
    have size := a.variation_bounds.1.trans a.variation_bounds.2
    have q := (Nat.pow_le_pow_right (by decide : 0 < 4) level.le).trans size
    unfold matrix
    split
    · exact ⟨(work_gt _ _ _).le,Nat.succ_le_succ
        (Nat.mul_le_mul (Nat.succ_le_succ (by rw [pow_two]; exact Nat.mul_le_mul_right m a.n_le)) q)⟩
    · omega

theorem parameter_bounds {b : ℕ} (hm : m ≤ 2^(b*P)) :
    height a.matrix m n = P+1 ∧
    2*P ≤ Nat.log 2 (variation a.matrix m n+2) ∧
    Nat.log 2 (variation a.matrix m n+2) ≤ b*P+1 ∧
    2*P ≤ Nat.log 2 m ∧ Nat.log 2 m ≤ b*P := by
  obtain ⟨lo,hi⟩ := a.variation_bounds
  have a2 : 2^(2*P) ≤ variation a.matrix m n := by
    rw [pow_mul]; exact lo
  have lower (x : ℕ) (hx : 2^(2*P) ≤ x) : 2*P ≤ Nat.log 2 x := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) hx
  have upper (x y : ℕ) (hx : x ≤ 2^y) : Nat.log 2 x ≤ y := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) hx
  have hn := a.hn
  have nn := a.n_le
  exact ⟨a.height_eq,lower _ (by omega),upper _ _ (by rw [pow_succ]; omega),
    lower _ (by omega),upper _ _ hm⟩
end Routes
end SharpFlow
