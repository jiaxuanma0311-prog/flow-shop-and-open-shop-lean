import T1.Run
import T1.Encoding
import T1.CostSearch
import Mathlib.Data.Prod.Lex
namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (v : Bool) (j : ℕ) (y : s.Op → ℤ)

abbrev Token := s.Op ×ₗ ℕ
def events : Finset s.Token :=
  univ.biUnion fun i : s.Op => if s.e v i ≤ j then
    (range (j-s.e v i+1)).image (fun d => toLex (i,d)) else ∅

def rowKey (t : s.Token) : Row :=
  let i := (ofLex t).1
  let d := (ofLex t).2
  (s.mac i.val,s.e v i,d, (Cost.quotient s (y i).toNat (2^d*2^(s.e v i))).1)
def colKey (t : s.Token) : Col := s.block (s.e v) j (ofLex t).1

theorem events_iff (i : s.Op) (d : ℕ) :
    toLex (i,d) ∈ s.events v j ↔ s.e v i ≤ j ∧ d ≤ j - s.e v i := by
  simp only [events,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨u,h⟩
    split at h
    next ht =>
      obtain ⟨k,hk,h⟩ := mem_image.mp h
      have eq : (u,k) = (i,d) := congrArg ofLex h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨ht,Nat.le_of_lt_succ (mem_range.mp hk)⟩
    next => simp at h
  · rintro ⟨h,k⟩
    exact ⟨i,by rw [if_pos h]; exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le k))⟩

theorem events_card (hj : j < s.q) : (s.events v j).card ≤ s.N*s.q := by
  have h : (univ : Finset s.Op).card ≤ s.N := by simpa using s.ops_le
  apply le_trans card_biUnion_le
  apply le_trans _ (Nat.mul_le_mul_right s.q h)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  split
  · exact card_image_le.trans ((card_range _).le.trans (by omega))
  · simp

def bounded := ∀ i : s.Op, 0 ≤ y i ∧ y i ≤ 160*(s.m:ℤ)

theorem key_eq (hy : s.bounded y) (i : s.Op) (d : ℕ) :
    s.rowKey v y (toLex (i,d)) = s.cell v y i d := by
  have h := (Cost.quotient_int s (y i) (hy i).1 (hy i).2 (2^d*2^s.e v i) (by positivity)).1
  push_cast at h
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h))

theorem visits (hy : s.bounded y) (i : s.Op) (r : Row) :
    r ∈ (s.layout v j y).cells i ↔ ∃ d, toLex (i,d) ∈ s.events v j ∧
      s.rowKey v y (toLex (i,d)) = r := by
  simp_rw [s.mem_cell,s.events_iff,s.key_eq v y hy]
  constructor
  · rintro ⟨a,d,b,c⟩; exact ⟨d,⟨a,b⟩,c⟩
  · rintro ⟨d,⟨a,b⟩,c⟩; exact ⟨a,d,b,c⟩

def rowNames := (Cost.reps (s.events v j) (s.rowKey v y)).image (s.rowKey v y)
def colNames := (Cost.reps univ (s.block (s.e v) j)).image (s.block (s.e v) j)

theorem names (hy : s.bounded y) :
    s.rowNames v j y = rows (s.layout v j y) ∧ s.colNames v j = cols (s.layout v j y) := by
  refine ⟨?_,(Cost.compact univ (s.block (s.e v) j)).1⟩
  rw [rowNames,(Cost.compact _ _).1]
  ext r
  simp only [mem_image,rows,mem_biUnion,mem_univ,true_and,s.visits v j y hy]
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨(ofLex t).1,(ofLex t).2,ht,he⟩
  · rintro ⟨i,d,ht,he⟩
    exact ⟨_,ht,he⟩

def number (t : s.Token) : ℝ :=
  let p := s.digits v (ofLex t).1 j
  p.1 / (p.2:ℝ)

/-- Initialize the active rectangle with zeros. Writes have distinct addresses. -/
def scatter : List s.Token → Row → Col → ℝ
  | [],_,_ => 0
  | t::ts,r,b => if s.rowKey v y t = r ∧ s.colKey v j t = b then
      s.number v j t else scatter ts r b

theorem scatter_ok (hy : s.bounded y) (r : Row) (b : Col) :
    s.scatter v j y (s.events v j).toList r b = FinalT1.entry (s.layout v j y) r b := by
  let a := s.layout v j y
  let hit := fun t : s.Token => s.rowKey v y t = r ∧ s.colKey v j t = b
  have occ (t : s.Token) (ht : t ∈ s.events v j) (hh : hit t) : occurs a r b (ofLex t).1 :=
    ⟨hh.2,(s.visits v j y hy _ _).2 ⟨(ofLex t).2,ht,hh.1⟩⟩
  have val (t : s.Token) (ht : t ∈ s.events v j) (hh : hit t) :
      s.number v j t = FinalT1.entry a r b := by
    have ho := occ t ht hh
    rw [FinalT1.entry,matrix,sum_eq_single_of_mem (ofLex t).1 (mem_univ _) (by
      intro i _ ne
      exact if_neg (fun he => ne ((s.legal v j y).unique _ _ _ _ he ho))),if_pos ho]
    exact (s.digits_exact v (ofLex t).1 j).symm
  have find (ts : List s.Token) (sub : ∀ t ∈ ts, t ∈ s.events v j) :
      s.scatter v j y ts r b = FinalT1.entry a r b ∨
      (s.scatter v j y ts r b = 0 ∧ ∀ t ∈ ts, ¬hit t) := by
    induction ts with
    | nil => simp [scatter]
    | cons t ts ih =>
      rw [scatter]
      split
      next ht => exact .inl (val t (sub t (by simp)) ht)
      next ht =>
        rcases ih (fun u hu => sub u (by simp [hu])) with yes|⟨zero,no⟩
        · exact .inl yes
        · exact .inr ⟨zero,by intro k hk; rcases List.mem_cons.mp hk with rfl|hk; exact ht; exact no k hk⟩
  rcases find (s.events v j).toList (fun _ ht => mem_toList.mp ht) with yes|⟨zero,no⟩
  · exact yes
  rw [zero,FinalT1.entry,matrix,sum_eq_zero,zero_div]
  intro i _
  apply if_neg
  intro h
  obtain ⟨d,ht,hr⟩ := (s.visits v j y hy _ _).1 h.2
  exact no _ (mem_toList.mpr ht) ⟨hr,h.1⟩

theorem matrix_small (hj : j < s.q) (r : Row) (b : Col) :
    Small (8*s.q + 2*Nat.log 2 s.B + 8) (FinalT1.entry (s.layout v j y) r b) := by
  unfold FinalT1.entry matrix
  by_cases hit : ∃ i, occurs (s.layout v j y) r b i
  · obtain ⟨i,hi⟩ := hit
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro t _ ne
      exact if_neg (fun he => ne ((s.legal v j y).unique _ _ _ _ he hi))),if_pos hi]
    exact s.small v i j hj
  · push_neg at hit
    simp only [hit,if_false,sum_const_zero,zero_div]
    exact ⟨0,1,by decide,by positivity,one_lt_pow₀ (by decide) (by omega),by simp⟩

end
end FinalT1.Shop
