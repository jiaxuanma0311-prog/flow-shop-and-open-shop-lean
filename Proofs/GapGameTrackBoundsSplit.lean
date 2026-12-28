import GapGameTrackBoundsBrute
import JointTagSplit

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

/-- Copy an already present prefix. The cost is the number of visits
including the terminal check. -/
def copyPrefix : ℕ → Bits → Bits × ℕ
  | 0, _ | _+1, [] => ([],1)
  | n+1, b::s =>
    let u := copyPrefix n s
    (b::u.1,u.2+1)

theorem copyPrefix_spec (n : ℕ) (s : Bits) :
    copyPrefix n s = (s.take n,(s.take n).length + 1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons b s => rw [copyPrefix,ih];rfl

/-- The checked request can be serialized by copying the exact prefix.
Charge a length scan and one subtraction in addition to the copy. -/
def reencode (s : Bits) (b : Parsed) : Bits × ℕ :=
  let w := copyPrefix (cut s b) s
  (w.1,s.length + 1 + w.2)

theorem reencode_bound {s : Bits} {b : Parsed} (h : result (scan s).state = some b) :
    (reencode s b).1 = b.requestBits ∧ (reencode s b).2 ≤ 2*s.length+2 := by
  have v := (cut_correct h).2.1
  have l : b.requestBits.length ≤ s.length := reencode_le h
  simp only [reencode,copyPrefix_spec,v]
  exact ⟨trivial,by omega⟩

/-- Either stop with a Boolean answer or return a checked instance
to the large-input routine. Costs here stop at the interface. -/
def gate (B q : ℕ) (s : Bits) : (Bool ⊕ Parsed) × ℕ :=
  let u := scan s
  match result u.state with
  | none => (.inl false,u.steps+1)
  | some b =>
    let g := u.steps + s.length + 4
    if cut s b = q then
      if q ≤ B then
        let answer := b.exhaustive
        (.inl answer.1,g+answer.2)
      else (.inr b,g)
    else (.inl false,g)

theorem gate_cost (B q : ℕ) (s : Bits) :
    (gate B q s).2 ≤ 2*s.length+5 + 2^B*(4*B+5) := by
  unfold gate
  dsimp only
  cases h : result (scan s).state with
  | none => simp only [(clock s).1];omega
  | some b =>
    simp only [(clock s).1]
    by_cases matchLen : cut s b = q
    · rw [if_pos matchLen]
      by_cases short : q ≤ B
      · have he := (cut_correct h).1
        have le : b.requestBits.length ≤ B := by omega
        have small := b.exhaustive_bound le
        rw [if_pos short]
        dsimp only
        omega
      · rw [if_neg short]
        dsimp only
        omega
    · rw [if_neg matchLen]
      dsimp only
      omega

theorem gate_large {s : Bits} {b : Parsed} {B q : ℕ}
    (go : (gate B q s).1 = .inr b) :
    result (scan s).state = some b ∧ B < q ∧
    b.requestBits.length = q ∧ s = b.requestBits ++ b.advice.toList ∧ q ≤ s.length := by
  unfold gate at go
  dsimp only at go
  cases h : result (scan s).state with
  | none => rw [h] at go;contradiction
  | some p =>
    rw [h] at go
    dsimp only at go
    by_cases he : cut s p = q
    · rw [if_pos he] at go
      by_cases short : q ≤ B
      · rw [if_pos short] at go;contradiction
      rw [if_neg short] at go
      have e : p = b := Sum.inr.inj go
      subst p
      have y := (cut_correct h).1
      exact ⟨rfl,lt_of_not_ge short,y.symm.trans he,successful h,by unfold cut at he;omega⟩
    · rw [if_neg he] at go;contradiction

end SharpFlow.Advice.Eliminate.Closing.Codec.Reader

namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
open Closing Closing.Codec Closing.FromSAT FlowShop.Game.Projection.Bundle.Apply Traversal
noncomputable section

/-- Equalities for declared and parsed lengths are both required on
arbitrary inputs. The exponential part never sees the table suffix. -/
def checkedLookup (B : ℕ) (large : ℕ → Reader.Parsed → Bool) (q : ℕ) (x t : Bits) :=
  if x.length = q then
    match (Reader.gate B q (x++t)).1 with
    | .inl y => y
    | .inr b => large (Prime.Search.rowIndex q) b
  else false

theorem large_checked {B q : ℕ} {x t : Bits} {b : Reader.Parsed}
    (declared : x.length = q) (h : (Reader.gate B q (x++t)).1 = .inr b) :
    B < q ∧ b.view.F.input b.view.x b.view.v b.view.k = x ∧ b.view.w = t := by
  obtain ⟨read,gt,len,_,_⟩ := Reader.gate_large h
  obtain ⟨he,l,r⟩ := Reader.cut_correct read
  rw [he,len,←declared,List.take_left] at l
  rw [he,len,←declared,List.drop_left] at r
  exact ⟨gt,l.symm,r.symm⟩

theorem checked_on_request (B : ℕ) (large : ℕ → Reader.Parsed → Bool)
    (F : Formula) (x v t : Bits) (k : ℕ) :
    let q := (F.input x v k).length
    checkedLookup B large q (F.input x v k) t = lookup B large q (F.input x v k) t := by
  intro q
  obtain ⟨b,read,view,_⟩ := unpack F x v t k
  have he : Reader.cut (F.input x v k ++ t) b = q := by
    rw [(Reader.cut_correct read).1,Reader.Parsed.requestBits,view]
  rw [checkedLookup,if_pos (show (F.input x v k).length = q from rfl)]
  simp only [lookup,Reader.gate,read,he,↓reduceIte]
  by_cases h : q ≤ B
  · rw [if_pos h,if_pos h]
    exact b.exhaustive_ok.1
  · rw [if_neg h,if_neg h]

theorem checked_combine {S : Format} {test : ℕ → Bits → Bits → Bool}
    {p : Parameters} {a z d L : ℕ} {A : Algorithm} {large : ℕ → Reader.Parsed → Bool}
    (run : LargeBranch p a z d L A S test large) :
    Matches p a z d L A S (dispatch S test (checkedLookup (cutoff p a z L) large)) := by
  intro F x v k t q clean
  have ht := cases_iff.mp clean
  have old := combine run F x v k t (cases_iff.mpr ht)
  rw [dispatch_solve (i:=q) rfl ht.1,checked_on_request]
  rw [dispatch_solve (i:=q) rfl ht.1] at old
  exact old


/-- This meter includes the outer length test, concatenation and the
branch selector. It excludes the large-case routine and row-index
calculation, which are only reached through the verified guard. -/
def stage (B q : ℕ) (x t : Bits) : (Bool ⊕ Reader.Parsed) × ℕ :=
  if x.length = q then
    let z := Reader.gate B q (x++t)
    (z.1,x.length+1+x.length+z.2+1)
  else (.inl false,x.length+1)

theorem stage_cost (B q : ℕ) (x t : Bits) :
    (stage B q x t).2 ≤ 4*(x.length+t.length)+7 + 2^B*(4*B+5) := by
  have h := Reader.gate_cost B q (x++t)
  rw [List.length_append] at h
  unfold stage
  split <;> dsimp only <;> omega

theorem stage_transfer {B q : ℕ} {x t : Bits} {b : Reader.Parsed}
    (go : (stage B q x t).1 = .inr b) :
    B < q ∧ q = x.length ∧ b.view.F.input b.view.x b.view.v b.view.k = x ∧ b.view.w = t := by
  unfold stage at go
  split at go
  · rename_i h
    have s := large_checked (b:=b) (B:=B) (t:=t) h go
    exact ⟨s.1,h.symm,s.2⟩
  · contradiction

theorem stage_eval (B : ℕ) (large : ℕ → Reader.Parsed → Bool) (q : ℕ) (x t : Bits) :
    checkedLookup B large q x t =
      (stage B q x t).1.elim id (large (Prime.Search.rowIndex q)) := by
  unfold stage checkedLookup
  by_cases h : x.length = q
  · rw [if_pos h,if_pos h]
    dsimp only
    cases (Reader.gate B q (x++t)).1 <;> rfl
  · rw [if_neg h,if_neg h]
    rfl

#print axioms stage_eval
#print axioms stage_cost
#print axioms stage_transfer

#print axioms checked_combine
#print axioms Reader.gate_cost
#print axioms Reader.reencode_bound
end
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
