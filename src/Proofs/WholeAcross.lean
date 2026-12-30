import WholeBudget
import WholeInner

namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop} {t : Op s → ℕ} {o u : Op s}
def date (q : Frame) := q.2 * 2^q.1

theorem date_order (lt : date (frame t o) < date (frame t u)) :
    rankOf s (frame t o) < rankOf s (frame t u) := by
  have a := Nat.mul_le_mul_right ((build s).H+1)
    (show date (frame t o)+1 ≤ date (frame t u) from lt)
  rw [Nat.succ_mul] at a
  have b : (frame t o).1 ≤ (build s).H := (build s).exp_le (valid s) o
  unfold rankOf
  unfold date at a
  omega

theorem rank_inj (eq : rankOf s (frame t o) = rankOf s (frame t u)) :
    frame t o = frame t u := by
  have d : date (frame t o) = date (frame t u) := by
    rcases lt_trichotomy (date (frame t o)) (date (frame t u)) with lt|e|gt
    · exact False.elim ((date_order lt).ne eq)
    · exact e
    · exact False.elim ((date_order gt).ne eq.symm)
  unfold rankOf at eq
  unfold date at d
  rw [d] at eq
  have fst := Nat.add_left_cancel eq
  rw [fst] at d
  exact Prod.ext fst (Nat.eq_of_mul_eq_mul_right (by positivity) d)

theorem member (t : Op s → ℕ) (o : Op s) : o ∈ pool t (frame t o) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

structure Colors (t : Op s → ℕ) where
  f : Frame → Op s → ℕ
  valid : ∀ q o, o ∈ short t q → f q o < A s
  cap : ∀ q i c, usage (short t q) v (f q) i c ≤ step s

def actual (c : Colors t) (i : ℕ) (o : Op s) :=
  front (frames t) (rankOf s) (cost s) (frame t o) +
    queue t (frame t o) (c.f (frame t o)) i o

variable (h : (build s).Certificate t) (c : Colors t) {i k : ℕ} (hi : i ∈ (v o).machines)
include h hi

theorem deadline :
    actual c i o + (v o).duration ≤ ∑ q ∈ frames t, cost s q := by
  rw [actual,add_assoc]
  exact le_trans (Nat.add_le_add_left
    (inner_cap h (c.cap _) (member t o) hi (c.valid _)) _)
    (front_total (present t o) _ _)

theorem precedes (lt : rankOf s (frame t o) < rankOf s (frame t u)) :
    actual c i o + (v o).duration ≤ actual c k u := by
  rw [actual,add_assoc]
  exact le_trans (Nat.add_le_add_left
    (inner_cap h (c.cap _) (member t o) hi (c.valid _)) _)
    ((front_lt (present t o) (cost s) lt).trans (Nat.le_add_right _ _))

theorem across (hu : i ∈ (v u).machines) (ne : (v o).job ≠ (v u).job) :
    actual c i o + (v o).duration ≤ actual c i u ∨
    actual c i u + (v u).duration ≤ actual c i o := by
  rcases lt_trichotomy (rankOf s (frame t o)) (rankOf s (frame t u)) with lt|eq|gt
  · exact Or.inl (precedes h c hi lt)
  · have d := rank_inj eq
    have m : o ∈ pool t (frame t u) := d ▸ member t o
    have pair := inner_mutex h (c.cap _) m hi (member t u) hu ne
    rw [actual,actual,d,add_assoc,add_assoc]
    exact pair.imp (Nat.add_le_add_left · _) (Nat.add_le_add_left · _)
  · exact Or.inr (precedes h c hu gt)

theorem inside (hk : k ∈ (v o).machines) (lt : i < k) :
    actual c i o + (v o).duration ≤ actual c k o := by
  rw [actual,actual,add_assoc]
  exact Nat.add_le_add_left (inner_route h (c.cap _) (member t o) hi lt hk) _

end
end FlowShop.Whole

