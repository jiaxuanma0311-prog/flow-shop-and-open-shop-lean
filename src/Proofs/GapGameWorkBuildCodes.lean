import GapGameWorkOrdered
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open Raw
variable {S : Type} {d : ℕ}

/-- Compare ordinary unsigned codes, with the most significant bit first. -/
def below (x y : Fin (d+1) → Bool) : Bool :=
  (List.finRange (d+1)).all fun i =>
    let matched := (List.finRange (d+1)).all fun j =>
      decide (j < i → x j = y j)
    decide (matched = true → x i = true → y i = true)

theorem below_eq (x y : Fin (d+1) → Bool) :
    below x y = true ↔ toLex x ≤ toLex y := by
  rw [←le_iff]
  simp only [below,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  rfl

def upper (x y : Fin (d+1) → Bool) :=
  if below x y then y else x

def scan (f : S → Fin (d+1) → Bool) (s : S) : List S → Fin (d+1) → Bool
  | [] => f s
  | t::l => upper (f t) (scan f s l)

theorem scan_le (f : S → Fin (d+1) → Bool) (s : S)
    (y : Fin (d+1) → Bool) (h : ∀ i, toLex (f i) ≤ toLex y) (l : List S) :
    toLex (scan f s l) ≤ toLex y := by
  induction l with
  | nil => exact h s
  | cons i l ih =>
    rw [scan,upper]
    split
    · exact ih
    · exact h i

theorem item_le (f : S → Fin (d+1) → Bool) (s i : S) (l : List S)
    (m : i ∈ l) : toLex (f i) ≤ toLex (scan f s l) := by
  induction l with
  | nil => simp at m
  | cons t l ih =>
    rw [scan,upper]
    by_cases w : below (f t) (scan f s l) = true
    · rw [if_pos w]
      rcases List.mem_cons.mp m with rfl|h
      · exact (below_eq _ _).mp w
      · exact ih h
    · rw [if_neg w]
      rcases List.mem_cons.mp m with rfl|h
      · exact le_rfl
      · exact (ih h).trans (le_of_not_ge ((below_eq _ _).not.mp w))

def first [Nonempty S] (s : Index S) : S :=
  s.items[0]'(by
    cases eq : s.items with
    | nil =>
      obtain ⟨x⟩ := (inferInstance : Nonempty S)
      have f := s.covers x
      simp [eq] at f
    | cons => simp)

def limit [Nonempty S] (s : Index S) (f : S ↪ (Fin (d+1) → Bool)) :=
  scan f (first s) s.items

theorem limit_valid [Nonempty S] (s : Index S) (f : S ↪ (Fin (d+1) → Bool))
    (ok : ∃ w, Codes f w) : Codes f (limit s f) := by
  obtain ⟨w,ok⟩ := ok
  have h (i : S) : toLex (f i) ≤ toLex w := (le_iff _ _).mp ((ok _).mp ⟨i,rfl⟩)
  obtain ⟨i,e⟩ := (ok w).mpr ((le_iff _ _).mpr le_rfl)
  have eq : limit s f = w := by
    apply toLex.injective
    apply le_antisymm (scan_le f _ w h s.items)
    exact (congrArg toLex e.symm).le.trans (item_le f _ i _ (s.covers i))
  exact eq.symm ▸ ok

/-- No hidden sorting or choice of a dictionary order. -/
def number [DecidableEq S] [Fintype S] (s : Index S) :
    S ≃ Fin (Fintype.card S) := s.rank.trans (finCongr s.size)

#print axioms limit_valid
end FlowShop.Game.Projection.Bundle.Apply.Work.Build

