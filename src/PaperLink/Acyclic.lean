import ShopModel.Job
import T1.Restore

namespace FinalT1.Shop

variable (s : FinalT1.Shop)

/-- Read the route of each job in input order. Its positions need not
be consecutive in the full list of operations. -/
def toRouted : ShopModel.Routed s.n s.m (Fin s.N) where
  owner i := ⟨s.job i, s.hj i⟩
  machine i := ⟨s.mac i, s.hi i⟩
  pos i := i.val
  time := s.p
  unique _ _ _ h := Fin.ext h

/-- A job of the acyclic input visits a given machine at most once. -/
theorem toRouted_acyclic (i j : Fin s.N)
    (hj : s.toRouted.owner i = s.toRouted.owner j)
    (hm : s.toRouted.machine i = s.toRouted.machine j) : i = j :=
  s.uniq i j (congrArg Fin.val hj) (congrArg Fin.val hm)

theorem toRouted_before (i j : Fin s.N) :
    s.toRouted.before i j ↔ i < j ∧ s.job i = s.job j :=
  ⟨fun h => ⟨h.2, congrArg Fin.val h.1⟩, fun h => ⟨Fin.ext h.2, h.1⟩⟩

theorem toRouted_conflict (i j : Fin s.N) :
    s.toRouted.conflict i j ↔ i ≠ j ∧ (s.job i = s.job j ∨ s.mac i = s.mac j) := by
  constructor
  · rintro ⟨ne, hm | hj⟩
    · exact ⟨ne, .inr (congrArg Fin.val hm)⟩
    · exact ⟨ne, .inl (congrArg Fin.val hj)⟩
  · rintro ⟨ne, hj | hm⟩
    · exact ⟨ne, .inr (Fin.ext hj)⟩
    · exact ⟨ne, .inl (Fin.ext hm)⟩

/-- Keep the same starting time at every visit, including zero-duration
ones, and the same real deadline in both representations. -/
theorem visits_iff (x : Fin s.N → ℝ) (C : ℝ) :
    Visits.Valid s.job s.mac s.p true (fun _ => True) x C ↔
    ShopModel.Feasible s.toRouted.time s.toRouted.before s.toRouted.conflict x C := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun i => h.times i trivial, ?_, ?_⟩
    · intro i j hb
      obtain ⟨lt, eq⟩ := (s.toRouted_before i j).mp hb
      exact h.order rfl i j trivial trivial lt eq
    · intro i j hc pi pj
      obtain ⟨ne, share⟩ := (s.toRouted_conflict i j).mp hc
      exact h.separate i j trivial trivial ne pi pj share
  · intro h
    refine ⟨h.nonneg, fun i _ => h.times i, ?_, ?_⟩
    · intro _ i j _ _ lt eq
      exact h.route i j ((s.toRouted_before i j).mpr ⟨lt, eq⟩)
    · intro i j _ _ ne pi pj share
      exact h.separated i j ((s.toRouted_conflict i j).mpr ⟨ne, share⟩) pi pj

theorem feasible_iff (x : Fin s.N → ℝ) (C : ℝ) :
    s.Feasible x C ↔
    ShopModel.Feasible s.toRouted.time s.toRouted.before s.toRouted.conflict x C :=
  s.visits_iff x C

theorem achievable_iff (C : ℝ) :
    (∃ x, s.Feasible x C) ↔
    ShopModel.Achievable s.toRouted.time s.toRouted.before s.toRouted.conflict C :=
  exists_congr fun x => s.feasible_iff x C

/-- The concrete load parameter in the acyclic algorithm is a lower
bound for every real schedule in the common model. -/
theorem routed_lower {x C}
    (h : ShopModel.Feasible s.toRouted.time s.toRouted.before s.toRouted.conflict x C) :
    (s.B : ℝ) ≤ C :=
  s.lower ((s.feasible_iff x C).mpr h)

theorem total_processing_le {x C} (h : s.Feasible x C) :
    ∑ i, (s.p i : ℝ) ≤ (s.m : ℝ) * C :=
  ((s.feasible_iff x C).mp h).total_load_le s.toRouted.machine
    (fun _ _ ne eq => ⟨ne, .inl eq⟩)

/-- The optimum over real schedules is attained by integer starting
times. The load bounds also cover the empty input and all-zero inputs. -/
theorem integral_optimum :
    ∃ (T : ℕ) (t : Fin s.N → ℕ),
      s.Feasible (fun i => (t i : ℝ)) (T : ℝ) ∧
      (∀ (x : Fin s.N → ℝ) (C : ℝ), s.Feasible x C → (T : ℝ) ≤ C) ∧
      s.B ≤ T ∧ ∑ i, (s.p i : ℝ) ≤ (s.m : ℝ) * (T : ℝ) := by
  obtain ⟨T, t, ht, hmin, hwork⟩ := s.toRouted.optimum
  refine ⟨T, t, (s.feasible_iff _ _).mpr ht, ?_, Nat.cast_le.mp (s.routed_lower ht), hwork⟩
  intro x C hx
  exact hmin C ⟨x, (s.feasible_iff x C).mp hx⟩

end FinalT1.Shop
