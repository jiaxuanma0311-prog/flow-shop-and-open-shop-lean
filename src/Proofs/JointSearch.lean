import EliminateDirectCost
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible
noncomputable section

/-- The table layout is part of the program, not a fixed choice of
enumerations for finite types. The validator and decision circuit may
both be produced by uniform simulation. -/
structure Runner where
  row : Nat → Nat
  slots : Nat → Nat
  fits : ∀ m q, q ≤ m → row q < slots m
  width : Nat → Nat
  cert : Nat → Nat
  verifier : Nat → Net Port
  decision : Nat → Net Port

namespace Runner
variable (A : Runner)
def table (i : ℕ) : Test :=
  ⟨(A.verifier i).rename (Advised.limit (A.width i)), A.width i, A.cert i⟩
def valid (i : ℕ) (x : Bits) := (A.table i).good x
theorem valid_iff (i : ℕ) (x : Bits) :
    A.valid i x ↔ x.length = A.width i ∧
      ¬ ∃ w : Bits, w.length = A.cert i ∧ (A.verifier i).run (read x w) = true := by
  by_cases h : x.length = A.width i
  · simp only [valid,table,Test.good,Net.run_rename,← h,Advised.limit_read]
  · simp [valid,table,Test.good,h]

structure Spec : Prop where
  good : ∀ i, ∃ x, A.valid i x
  decision : ∀ (F : Formula) (x v : Bits) (k : Nat) (t : Bits),
    A.valid (A.row (F.input x v k).length) t →
    ((A.decision (F.input x v k).length).run (read [] (F.input x v k ++ t)) = true ↔
      ∃ z : Bits, z.length = k ∧ F.sat x (v++z) = true)

def fixedInput (p : Net Port) (pins : List Port) : Net Port :=
  p.rename (wire (fun _ => .lit false) Port.lit pins)

theorem fixed_eval (p : Net Port) (pins : List Port) (x v : Bits) :
    (fixedInput p pins).run (read x v) = p.run (read [] (pins.map (read x v))) := by
  rw [fixedInput,Net.run_rename,wire_eval _ _ _ _ []
    (fun i => by simp [read,atBit]) (fun _ => rfl)]

def widths (m : Nat) := (List.range (A.slots m)).map A.width

theorem slot_width (m i : Nat) (hi : i < A.slots m) :
    (A.widths m)[i]?.getD 0 = A.width i := by
  simp [widths,List.getElem?_range,hi]

def ask (F : Formula) (keys n : Nat) (t : List Bits) (k : Nat) : Net Port :=
  let q := F.q keys n k
  let a := t[A.row q]?.getD []
  fixedInput (A.decision q) (pins F keys n k a)

theorem ask_size (F : Formula) (keys n : Nat) (t : List Bits) (k : Nat) :
    (A.ask F keys n t k).size = (A.decision (F.q keys n k)).size := by
  simp [ask,fixedInput]

def family (s : A.Spec) (F : Formula) (keys n : Nat) : Family F.check n keys where
  widths := A.widths (F.q keys n 0)
  good := A.valid
  plan := A.ask F keys n
  row := fun _ _ k => A.row (F.q keys n k)
  existsRow := by
    intro i hi
    obtain ⟨t,ht⟩ := s.good i
    rw [A.slot_width _ _ (by simpa [widths] using hi)]
    exact ⟨t,ht.1,ht⟩
  inRange := by
    intro x v k _ _
    simp only [widths,List.length_map,List.length_range]
    apply A.fits
    unfold Formula.q
    omega
  decides := by
    rintro t _ x v k rfl rfl h
    have dec := s.decision F x v k (t[A.row (F.q x.length (v.length+k) k)]?.getD [])
    rw [input_length] at dec
    simp only [query,ask,fixed_eval,pins_eval,extension,check_sat]
    exact dec h

def findTable (s : A.Spec) (i : Nat) : Bits :=
  let T := A.table i
  let D := A.family s (encode T.V T.b) T.a (T.b + T.V.size)
  let E := A.family s (encode (T.accept D) T.a) 0 (T.width D)
  T.choose D E

theorem findTable_valid (s : A.Spec) (i : Nat) : A.valid i (A.findTable s i) := by
  unfold valid
  unfold findTable
  apply Test.choose_correct
  obtain ⟨x,hx⟩ := s.good i
  exact ⟨x,hx⟩

def solve (s : A.Spec) (F : Formula) (x v : Bits) (k : Nat) : Bool :=
  let q := (F.input x v k).length
  let t := A.findTable s (A.row q)
  (A.decision q).run (read [] (F.input x v k ++ t))

theorem solve_iff (s : A.Spec) (F : Formula) (x v : Bits) (k : Nat) :
    A.solve s F x v k = true ↔ ∃ z : Bits, z.length = k ∧ F.sat x (v++z) = true :=
  s.decision F x v k _ (A.findTable_valid s _)

theorem sat_without_advice (s : A.Spec) (F : Formula) (n : Nat) :
    A.solve s F [] [] n = true ↔ ∃ w : Bits, w.length = n ∧ F.sat [] w = true :=
  A.solve_iff s F [] [] n

end Runner
end
end SharpFlow.Advice.Eliminate.Sampling.Flexible
