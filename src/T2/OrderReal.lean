import T2.OrderSchedule
namespace FinalT2.Order
open SharpFlow FlowShop Finset

variable {m n i j k r U : ℕ} {p ρ : Grid}

variable {s : ℕ → ℕ → ℝ} {C : ℝ}

noncomputable def ofReal (n : ℕ) (s : ℕ → ℕ → ℝ) : Grid :=
  before n (fun i j => ⌊s i j⌋₊)

theorem ofReal_range (s : ℕ → ℕ → ℝ) (i : ℕ) (hj : j < n) :
    ofReal n s i j < n := before_lt hj _ _

def Positive (m n : ℕ) (p : Grid) := ∀ i j, i < m → j < n → 0 < p i j

theorem machine_order (run : RealTimes.Rectangular p s m n C) (pos : Positive m n p)
    (hi : i < m) (hj : j < n) (hk : k < n) (ne : j ≠ k) :
    s i j + p i j ≤ s i k ∨ s i k + p i k ≤ s i j := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact run.mutex i j k hi lt hk (pos i j hi hj) (pos i k hi hk)
  exact (run.mutex i k j hi gt hj (pos i k hi hk) (pos i j hi hj)).symm

theorem ofReal_increases (run : RealTimes.Rectangular p s m n C) (pos : Positive m n p)
    (hi : i < m) (hj : j < n) (e : s i j + p i j ≤ s i k) :
    ofReal n s i j < ofReal n s i k := by
  have h := RealTimes.floor_step (run.nonneg i j hi hj) e
  have a := pos i j hi hj
  exact before_mono (ρ:=fun x y => ⌊s x y⌋₊) hj (by dsimp;omega)

theorem ofReal_rows (run : RealTimes.Rectangular p s m n C) (pos : Positive m n p) :
    StrictRows m n (ofReal n s) := by
  intro i j k hi hj hk eq
  by_contra ne
  rcases machine_order run pos hi hj hk ne with l|r
  · exact (ofReal_increases run pos hi hj l).ne eq
  · exact (ofReal_increases run pos hi hk r).ne eq.symm

theorem ofReal_respects (run : RealTimes.Rectangular p s m n C) (pos : Positive m n p) :
    Respects m n p (ofReal n s) s := by
  intro i j k hi hj hk lt
  have ne : j ≠ k := fun h => lt.ne (congrArg (ofReal n s i) h)
  exact (machine_order run pos hi hj hk ne).resolve_right
    (fun r => lt.asymm (ofReal_increases run pos hi hk r))

theorem respects_iff (run : RealTimes.Rectangular p s m n C) (pos : Positive m n p) :
    Respects m n p ρ s ↔
      ∀ i j k, i < m → j < n → k < n → ρ i j < ρ i k → s i j < s i k := by
  have strict (i j) (hi : i < m) (hj : j < n) : s i j < s i j + p i j :=
    lt_add_of_pos_right _ (Nat.cast_pos.mpr (pos i j hi hj))
  constructor
  · intro h i j k hi hj hk e
    exact (strict i j hi hj).trans_le (h i j k hi hj hk e)
  · intro h i j k hi hj hk e
    have ne : j ≠ k := fun a => e.ne (congrArg (ρ i) a)
    exact (machine_order run pos hi hj hk ne).resolve_right (fun r =>
      (h i j k hi hj hk e).asymm ((strict i k hi hk).trans_le r))

theorem remap (hm : 0 < m) (hn : 0 < n) (run : RealTimes.Rectangular p s m n C)
    (pos : Positive m n p) :
    let ρ := ofReal n s
    StrictRows m n ρ ∧ (∀ i j, i < m → j < n → ρ i j < n) ∧
    Respects m n p ρ s ∧
    Compose.Schedule p (earliest m n p ρ) m n (span m n p ρ) ∧
    (∀ i j, i < m → j < n → (earliest m n p ρ i j : ℝ) ≤ s i j) ∧
    (span m n p ρ : ℝ) ≤ C := by
  intro ρ
  have rows := ofReal_rows run pos
  have ord := ofReal_respects run pos
  exact ⟨rows, fun i _ _ hj => ofReal_range s i hj,ord,schedule rows p,
    dominates run ord,span_dominates hm hn run ord⟩

#print axioms remap
#print axioms respects_iff

end FinalT2.Order

