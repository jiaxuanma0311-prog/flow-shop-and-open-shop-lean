import RouteMatchingSolver
namespace SharpFlow.Tests.Ports.Numbered.Quote
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 2400


variable {a : Dense} {m n : ℕ}

theorem Shape.row (h : Shape m n a) (i : ℕ) (hi : i < a.size) :
    a[i].size = n := by
  obtain ⟨r,hget,size⟩ := h.2 i (hi.trans_eq h.1)
  rw [Array.getElem?_eq_getElem hi] at hget
  cases hget
  exact size

theorem read_cell (a : Dense) (i j : ℕ)
    (hi : i < a.size) (hj : j < a[i].size) :
    read a i j = a[i][j] := by
  simp only [read,Array.getElem?_eq_getElem hi,Option.some_bind,
    Array.getElem?_eq_getElem hj,Option.getD_some]

theorem Shape.repack (h : Shape m n a) : pack m n (read a) = a := by
  let t := pack m n (read a)
  have s : Shape m n t := pack_shape _ _ _
  apply Array.ext (s.1.trans h.1.symm)
  intro i hi hk
  apply Array.ext ((s.row i hi).trans (h.row i hk).symm)
  intro j hj hl
  have e : read t i j = read a i j :=
    cells m n (read a) i j (hk.trans_eq h.1) (hl.trans_eq (h.row i hk))
  exact (read_cell t i j hi hj).symm.trans (e.trans (read_cell a i j hk hl))

/-- Only the scalar and effort returned by R are used in the
    computation. The schedule is its correctness witness. -/
abbrev Plan := Dense → ℕ → ℕ → ℝ

def integer (R : Solver) (start : Plan) : Algorithm where
  start m n r := start (pack m n r)
  time m n r := ((R (pack m n r)).1 : ℝ)

theorem matches_integer (R : Solver) (start : Plan) : Matches R (integer R start) := by
  intro a m n shape _ _ _
  simp only [integer,shape.repack,Nat.floor_natCast]

def Quality (R : Solver) (start : Plan) (j : Scale) (L p d : ℕ) :=
  ∀ (a : Dense) (m n : ℕ), Shape m n a → 2 ≤ n → n ≤ m →
    L ≤ j.eval m n (read a) → Eliminate.Restricted (read a) m n →
    RealTimes.Rectangular (read a) (start a) m n (R a).1 ∧
    ∀ y C, RealTimes.Rectangular (read a) y m n C →
      (d:ℝ) * (R a).1 ≤ ((p * (j.eval m n (read a) + 1):ℕ):ℝ) * C

theorem guarantees {R : Solver} {start : Plan} {j : Scale} {L p d : ℕ}
    (ok : Quality R start j L p d) : Guarantees (integer R start) j L p d := by
  intro m n r hn hm size strict
  have h := cells m n r
  obtain ⟨feas,ratio⟩ := ok _ m n (pack_shape m n r) hn hm
    (size.trans_eq (h.scale j).symm) (h.symm.restricted strict)
  refine ⟨h.feasible feas,?_⟩
  intro y C schedule
  have z := ratio y C (h.symm.feasible schedule)
  rw [h.scale j] at z
  exact z

end SharpFlow.Tests.Ports.Numbered.Quote
#print axioms SharpFlow.Tests.Ports.Numbered.Quote.matches_integer
#print axioms SharpFlow.Tests.Ports.Numbered.Quote.guarantees

