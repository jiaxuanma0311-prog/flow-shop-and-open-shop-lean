import EliminateGuard

namespace SharpFlow.Advice.Eliminate.Sampling
noncomputable section

structure Direct (b : ℕ) where
  row : Nat → Nat
  slots : Nat → Nat
  fits : ∀ m q, q ≤ m → row q < slots m
  shape : ∀ i, Shape i b
  body : Nat → Net Port
  decision : Nat → Net Port
  core : ∀ i, (shape i).Core (body i)
namespace Direct
variable {b : ℕ} (A : Direct b)
def verifier (i : ℕ) := (A.shape i).guard (A.body i)
def cert (i : ℕ) := (A.shape i).proofBits
def table (i : ℕ) : Test :=
  ⟨(A.verifier i).rename (Advised.limit (A.shape i).bits), (A.shape i).bits, A.cert i⟩
def valid (i : ℕ) (x : Bits) := (A.table i).good x
def width (i : ℕ) := (A.shape i).bits

theorem valid_iff (i : ℕ) (x : Bits) :
    A.valid i x ↔ x.length = A.width i ∧ (A.shape i).clean x = true ∧ (A.shape i).goodTable x := by
  rw [width,← (A.shape i).sound (A.core i) x]
  by_cases h : x.length = (A.shape i).bits
  · simp only [valid,table,Test.good,Shape.test,verifier,cert,Net.run_rename,← h,Advised.limit_read]

  · simp [valid,table,Test.good,Shape.test,h]
theorem good (i : ℕ) : ∃ x, A.valid i x := by
  obtain ⟨x,hx⟩ := (A.shape i).encoded_good
  exact ⟨x,(A.valid_iff i x).mpr hx⟩

structure Spec : Prop where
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
    obtain ⟨t,ht⟩ := A.good i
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
  obtain ⟨x,hx⟩ := A.good i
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

end Direct
end
end SharpFlow.Advice.Eliminate.Sampling



