import GapGameClosingCompare

namespace SharpFlow.Advice.Eliminate.Closing
open Traversal
noncomputable section
set_option maxHeartbeats 1200000

/-- An input is admitted by one ordinary encoded SAT test. -/
def Admissible (q : ℕ) (w : Bits) :=
  let S := chosenShape q
  w.length = S.bits ∧ ¬ ∃ z : Bits,
    z.length = S.proofBits + S.verifierNet.size ∧ S.badFormula.sat w z = true

theorem admit_iff (q : ℕ) (w : Bits) :
    Admissible q w ↔ w.length = (chosenShape q).bits ∧ clear q w := by
  unfold Admissible
  apply and_congr_right
  intro len
  rw [(chosenShape q).query_iff w len,clear,(chosenShape q).check_complete w]

structure Request where
  F : Formula
  x : Bits
  v : Bits
  k : ℕ
  w : Bits
  legal : Admissible (F.input x v k).length w

def Request.q (r : Request) := (r.F.input r.x r.v r.k).length
def Request.bits (r : Request) := r.F.input r.x r.v r.k ++ r.w

theorem Request.length (r : Request) :
    r.bits.length = r.q + (chosenShape r.q).bits := by
  rw [bits,List.length_append,((admit_iff _ _).mp r.legal).1]
  rfl

variable {a h z d L c : ℕ} {B H : ℝ} {C : Context a h z B H}

/-- Selection is made independently of the hypothetical algorithm.
    In particular it is unnecessary to compute the admission test
    before accessing the selected matrix. -/
structure Selector (C : Context a h z B H) (L d : ℕ) where
  call : Request → Call
  checked : ∀ r, Valid (C.sources.cutoff L) L a h z d r.F r.x r.v r.k (call r)

theorem Context.selector (C : Context a h z B H) (L : ℕ) (fit : Fits B H d) :
    Nonempty (Selector C L d) := by
  have existsCall (r : Request) := C.prepare (L:=L) fit r.w
    ((admit_iff _ _).mp r.legal).2 (F:=r.F) (x:=r.x) (v:=r.v) (k:=r.k)
  exact ⟨fun r => (existsCall r).choose,fun r => (existsCall r).choose_spec.1⟩

theorem Selector.bill (s : Selector C L d) (r : Request) :
    (s.call r).scalar ≤ (s.call r).charge ∧
      (s.call r).charge ≤ (r.q+2)^MatrixPlan.degree h z :=
  ⟨(s.checked r).2.1,(s.checked r).1.bound⟩

namespace Machine
variable (M : Machine)

def decision (c q : ℕ) := M.circuit q (q+(chosenShape q).bits) ((q+2)^c)

/-- This is a computational obligation about the two actual integers,
    before any comparison. There is one spatially invariant local
    transition rule for all lengths and all padded advice queries. -/
def Realizes (c : ℕ) (s : Selector C L d) (A : Algorithm) :=
  ∀ r : Request, M.outputs r.q r.bits.length ((r.q+2)^c) r.bits
    (Call.operands d A (s.call r))

variable {M} {s : Selector C L d} {A : Algorithm}

theorem Realizes.exec (run : M.Realizes c s A) (r : Request) :
    (M.decision c r.q).run (read [] r.bits) = (s.call r).reply d A := by
  unfold decision
  rw [← r.length]
  exact M.correct (Nat.pow_pos (by omega)) (run r)

theorem Realizes.plans (run : M.Realizes c s A)
    (F : Formula) (x v : Bits) (k : ℕ) (w : Bits)
    (len : w.length = (chosenShape (F.input x v k).length).bits)
    (valid : clear (F.input x v k).length w) :
    ∃ (result : Algorithm → Bool) (cost : ℕ),
        MatrixPlan (C.sources.cutoff L) L a h z d F x v k result cost ∧
        (M.decision c (F.input x v k).length).run (read [] (F.input x v k ++ w)) =
          result A := by
  let r : Request := ⟨F,x,v,k,w,(admit_iff _ _).mpr ⟨len,valid⟩⟩
  exact ⟨_,_,(s.checked r).1,run.exec r⟩

theorem Realizes.gates {j : Scale} (run : M.Realizes c s A) (fit : Fits B H d)
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    ∃ k, Nonempty (C.sources.Gates fit A L k) := by
  obtain ⟨b,hb⟩ := Sampling.Shape.poly_body alphabet
  refine ⟨max b (M.exponent c),⟨Sources.from_matrix C.sources fit quality
      (fun i => (shapeFor i (by decide : 2 ≤ 26)).body) (M.decision c)
      (fun i => (shapeFor i (by decide : 2 ≤ 26)).body_correct) ?_ ?_ run.plans⟩⟩
  · exact fun i => (hb i _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact fun q => (M.size q _ c).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

#print axioms Realizes.gates
end Machine
end
end SharpFlow.Advice.Eliminate.Closing
