import T4.PadSchedule
import Mathlib.Data.Real.Archimedean

namespace FinalT4

variable {M J : Type}

def RealApart (a : ℝ) (p : Nat) (b : ℝ) (q : Nat) : Prop :=
  a + p ≤ b ∨ b + q ≤ a

/-- Only positive operations occupy resources. Both empty rows and zero cells are allowed. -/
structure RealSchedule (P : M → J → Nat) (T : ℝ) (s : M → J → ℝ) : Prop where
  time : 0 ≤ T
  nonneg : ∀ m j, 0 < P m j → 0 ≤ s m j
  fin : ∀ m j, 0 < P m j → s m j + P m j ≤ T
  row : ∀ m j k, j ≠ k → 0 < P m j → 0 < P m k →
      RealApart (s m j) (P m j) (s m k) (P m k)
  col : ∀ j m n, m ≠ n → 0 < P m j → 0 < P n j →
      RealApart (s m j) (P m j) (s n j) (P n j)

def RealFeasible (P : M → J → Nat) (T : ℝ) := ∃ s, RealSchedule P T s

def RealBest (P : M → J → Nat) (t : ℝ) :=
  RealFeasible P t ∧ ∀ T, RealFeasible P T → t ≤ T

variable {P : M → J → Nat} {T : ℝ} {s : M → J → ℝ} {t : Nat} {r : M → J → Nat}

theorem RealSchedule.zeros (h : RealSchedule P T s) :
    ∃ s', RealSchedule P T s' ∧ (∀ m j, P m j = 0 → s' m j = 0) ∧
      ∀ m j, 0 < P m j → s' m j = s m j := by
  let u := fun m j => if 0 < P m j then s m j else 0
  have hu : ∀ m j, 0 < P m j → u m j = s m j := fun _ _ h => if_pos h
  refine ⟨u,⟨h.time,?_,?_,?_,?_⟩,fun m j e => by simp [u,e],hu⟩
  · intro m j p
    rw [hu m j p]
    exact h.nonneg _ _ p
  · intro m j p
    rw [hu m j p]
    exact h.fin _ _ p
  · intro m j k ne p q
    rw [hu m j p, hu m k q]
    exact h.row m j k ne p q
  · intro j m n ne p q
    rw [hu m j p, hu n j q]
    exact h.col j m n ne p q

private theorem floor_finish {a b : ℝ} {p : Nat} (ha : 0 ≤ a) (h : a + p ≤ b) :
    ⌊a⌋₊ + p ≤ ⌊b⌋₊ := by
  rw [← Nat.floor_add_natCast ha p]
  exact Nat.floor_mono h

theorem RealSchedule.floor (h : RealSchedule P T s) :
    Schedule P ⌊T⌋₊ (fun m j => ⌊s m j⌋₊) := by
  refine ⟨fun m j p => floor_finish (h.nonneg _ _ p) (h.fin _ _ p),?_,?_⟩
  · intro m j k ne p q
    exact (h.row m j k ne p q).imp (floor_finish (h.nonneg _ _ p)) (floor_finish (h.nonneg _ _ q))
  · intro j m n ne p q
    exact (h.col j m n ne p q).imp (floor_finish (h.nonneg _ _ p)) (floor_finish (h.nonneg _ _ q))

/-- A makespan is a feasible horizon attained by a positive operation, or zero. -/
def RealMakespan (P : M → J → Nat) (T : ℝ) (s : M → J → ℝ) :=
  RealSchedule P T s ∧ (T = 0 ∨ ∃ m j, 0 < P m j ∧ s m j + P m j = T)

def IntMakespan (P : M → J → Nat) (T : Nat) (s : M → J → Nat) :=
  Schedule P T s ∧ (T = 0 ∨ ∃ m j, 0 < P m j ∧ s m j + P m j = T)

/-- Observation 2, including equality for the actual maximum. -/
theorem observation2 (h : RealMakespan P T s) :
    IntMakespan P ⌊T⌋₊ (fun m j => ⌊s m j⌋₊) := by
  refine ⟨h.1.floor,?_⟩
  rcases h.2 with rfl | ⟨m,j,p,eq⟩
  · exact Or.inl Nat.floor_zero
  · exact Or.inr ⟨m,j,p,(Nat.floor_add_natCast (h.1.nonneg _ _ p) _).symm.trans
      (congrArg Nat.floor eq)⟩

private theorem cast_finish {a b p : Nat} (h : a + p ≤ b) : (a : ℝ) + p ≤ b := by
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr h

theorem Schedule.real (h : Schedule P t r) :
    RealSchedule P t (fun m j => (r m j : ℝ)) := by
  refine ⟨Nat.cast_nonneg _,fun _ _ _ => Nat.cast_nonneg _,fun m j p => cast_finish (h.fin m j p),?_,?_⟩
  · intro m j k ne p q
    exact (h.row m j k ne p q).imp cast_finish cast_finish
  · intro j m n ne p q
    exact (h.col j m n ne p q).imp cast_finish cast_finish

theorem RealFeasible.floor (h : RealFeasible P T) : Feasible P ⌊T⌋₊ := by
  obtain ⟨s,hs⟩ := h
  exact ⟨_,hs.floor⟩

theorem RealFeasible.time (h : RealFeasible P T) : 0 ≤ T := h.choose_spec.time

theorem Feasible.real (h : Feasible P t) : RealFeasible P t := ⟨_,h.choose_spec.real⟩

theorem RealFeasible.mono {U : ℝ} (h : RealFeasible P T) (hu : T ≤ U) : RealFeasible P U := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,hs.time.trans hu,hs.nonneg,fun m j p => (hs.fin m j p).trans hu,hs.row,hs.col⟩

theorem real_best (_ht : 0 < t) (h : Best P t) : RealBest P (t : ℝ) := by
  refine ⟨h.1.real,fun T ht => ?_⟩
  exact le_trans (Nat.cast_le.mpr (h.2 _ ht.floor)) (Nat.floor_le ht.time)

variable [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J]

theorem pad_real_best (ht : 6 ≤ T) (h : RealBest P T) : RealBest (pad P) T := by
  have six : 6 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using ht)
  refine ⟨(pad_extend six h.1.floor).real.mono (Nat.floor_le h.1.time),?_⟩
  intro U hu
  exact (h.2 _ (pad_restrict hu.floor).real).trans (Nat.floor_le hu.time)

/-- Lemma 10 for any finite simple bipartite matrix satisfying the load and degree hypotheses. -/
theorem lemma10 (valid : Valid P) (ht : 6 ≤ T) (h : RealBest P T) :
    Fintype.card (PadIndex M J) = 3 * (Fintype.card M + Fintype.card J) ∧
    Balanced (pad P) ∧ RealBest (pad P) T :=
  ⟨pad_card M J,pad_balanced valid,pad_real_best ht h⟩

end FinalT4
