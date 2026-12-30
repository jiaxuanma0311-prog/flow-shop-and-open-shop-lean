import ShopModel.Serial
import ShopModel.Floor
import ShopModel.Load
import Mathlib.Data.Finset.Lattice.Fold

namespace ShopModel
open Finset

/-- The pair (job, position on its route) identifies an input operation.
    A machine number may appear more than once on a route. -/
structure Routed (n m : ℕ) (ops : Type*) where
  owner : ops → Fin n
  machine : ops → Fin m
  pos : ops → ℕ
  time : ops → ℕ
  unique : ∀ i j, owner i = owner j → pos i = pos j → i = j

namespace Routed

variable {n m : ℕ} {ι : Type*} (S : Routed n m ι)

def before (i j : ι) : Prop := S.owner i = S.owner j ∧ S.pos i < S.pos j

def conflict (i j : ι) : Prop := i ≠ j ∧ (S.machine i = S.machine j ∨ S.owner i = S.owner j)

theorem transitive : Transitive S.before :=
  fun _ _ _ h k => ⟨h.1.trans k.1, lt_trans h.2 k.2⟩

variable [Fintype ι]

def width : ℕ := univ.sup S.pos + 1
def rank (i : ι) : ℕ := (S.owner i).val * S.width + S.pos i

private theorem ranked {i j : ι}
    (h : (S.owner i).val < (S.owner j).val ∨ S.before i j) : S.rank i < S.rank j := by
  refine serial_order (job := fun a => (S.owner a).val) (pos := S.pos)
    (width := S.width) (fun a => Nat.lt_succ_of_le (le_sup (mem_univ a))) ?_
  exact h.imp_right fun ⟨eq, lt⟩ => ⟨congrArg Fin.val eq, lt⟩

theorem rank_inj : Function.Injective S.rank := by
  intro i j h
  rcases lt_trichotomy (S.owner i).val (S.owner j).val with a|a|a
  · exact ((S.ranked (.inl a)).ne h).elim
  · have eq := Fin.ext a
    apply S.unique i j eq
    unfold rank at h
    rw [eq] at h
    exact Nat.add_left_cancel h
  · exact ((S.ranked (i := j) (j := i) (.inl a)).ne h.symm).elim

def serial (i : ι) : ℕ := serialStart S.time S.rank i
def work : ℝ := ∑ i, (S.time i : ℝ)

/-- The same serial schedule competes against every real feasible schedule. -/
theorem m_approx :
    Feasible S.time S.before S.conflict (fun i => (S.serial i : ℝ)) S.work ∧
    ∀ C, Achievable S.time S.before S.conflict C → S.work ≤ (m : ℝ) * C := by
  refine ⟨serial_feasible S.time S.rank S.before S.conflict
    (fun _ _ h => S.ranked (.inr h)) (fun _ _ h eq => h.1 (S.rank_inj eq)), ?_⟩
  rintro C ⟨_, hs⟩
  exact hs.total_load_le S.machine fun _ _ ne eq => ⟨ne, .inl eq⟩

theorem optimum :
    ∃ (T : ℕ) (s : ι → ℕ),
      Feasible S.time S.before S.conflict (fun i => (s i : ℝ)) (T : ℝ) ∧
      (∀ C, Achievable S.time S.before S.conflict C → (T : ℝ) ≤ C) ∧
      S.work ≤ (m : ℝ) * T := by
  obtain ⟨T, s, h, hmin⟩ := exists_integral_optimum ⟨_, _, S.m_approx.1⟩
  exact ⟨T, s, h, hmin, S.m_approx.2 _ ⟨_, h⟩⟩

end Routed
end ShopModel
