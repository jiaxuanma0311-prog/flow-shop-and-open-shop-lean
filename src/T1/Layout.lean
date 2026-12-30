import T1.Li
import T1.Initial

namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (v : Bool) (j : ℕ) (y : s.Op → ℤ)

def cell (i : s.Op) (d : ℕ) : Row :=
  (s.mac i.val,s.e v i,d,y i / (2^d*2^(s.e v i)))

def layout : Layout s.Op Row Col where
  col := s.block (s.e v) j
  depth := fun i => j - s.e v i
  coeff := s.c v
  width := fun i => if s.e v i ≤ j then 1 else 0
  cells := fun i => if s.e v i ≤ j then
    (range (j - s.e v i + 1)).image (s.cell v y i) else ∅

theorem mem_cell (i : s.Op) (r : Row) :
    r ∈ (s.layout v j y).cells i ↔
      s.e v i ≤ j ∧ ∃ d ≤ j - s.e v i, s.cell v y i d = r := by
  by_cases h : s.e v i ≤ j
  · simp [layout,h,Nat.lt_succ_iff]
  · simp [layout,h]

theorem legal : Legal (s.layout v j y) := by
  constructor
  · intro r b i t hi ht
    have job : s.job i.val = s.job t.val := congrArg Prod.fst (hi.1.trans ht.1.symm)
    obtain ⟨_,d,_,a⟩ := (s.mem_cell v j y i r).mp hi.2
    obtain ⟨_,f,_,b⟩ := (s.mem_cell v j y t r).mp ht.2
    exact Subtype.ext (s.uniq i.val t.val job (congrArg Prod.fst (a.trans b.symm)))
  · intro i
    simp only [layout]
    split
    · rw [mul_one]
      exact card_image_le.trans (card_range _).le
    · simp
  · intro i
    simp only [layout]
    split
    · push_cast
      have := s.c_pos v i
      nlinarith [s.c_le v i]
    · simp
  · intro b
    apply le_trans _ (s.budget (s.e v) j b).le
    apply sum_le_sum
    intro i _
    by_cases g : s.e v i ≤ j <;> by_cases k : s.block (s.e v) j i = b <;>
      simp [layout,w,atScale,g,k]

theorem dims (hj : j < s.q) :
    (rows (s.layout v j y)).card ≤ s.N*s.q ∧ (cols (s.layout v j y)).card ≤ s.N := by
  have h : (univ : Finset s.Op).card ≤ s.N := by simpa using s.ops_le
  refine ⟨card_biUnion_le.trans ?_,card_image_le.trans h⟩
  apply le_trans _ (Nat.mul_le_mul_right s.q h)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have u := (s.legal v j y).size i
  apply u.trans
  simp only [layout]
  split <;> simp; omega

theorem indexed (m a : ℕ) (ha : a ≤ j) :
    Indexed (s.layout v j y) (fun i => s.mac i.val = m ∧ s.e v i = a) y (2^a) (j-a) := by
  refine ⟨fun i h => by simp [layout,h.2],?_⟩
  intro d hd z inside _
  refine ⟨(m,a,d,z),?_⟩
  intro i
  have pos : 0 < (2:ℤ)^d * 2^a := by positivity
  have inside_eq : inside i ↔ s.mac i.val = m ∧ s.e v i = a ∧ y i / (2^d*2^a) = z := by
    rw [show y i / (2^d*2^a) = z ↔
        z ≤ y i / (2^d*2^a) ∧ y i / (2^d*2^a) < z+1 by omega,
        Int.le_ediv_iff_mul_le pos,Int.ediv_lt_iff_lt_mul pos]
    exact and_assoc
  rw [inside_eq,s.mem_cell]
  constructor
  · rintro ⟨_,l,_,eq⟩
    simp only [cell,Prod.mk.injEq] at eq
    obtain ⟨hm,he,rfl,hx⟩ := eq
    exact ⟨hm,he,by rw [← he]; exact hx⟩
  · rintro ⟨hm,he,hx⟩
    exact ⟨by omega,d,by omega,by simp [cell,hm,he,hx]⟩

end
end FinalT1.Shop

