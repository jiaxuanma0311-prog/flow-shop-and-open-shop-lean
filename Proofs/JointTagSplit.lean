import JointTagDispatch
import GapGameTrackParseGame
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
open Closing Closing.Codec Closing.FromSAT FlowShop.Game.Projection.Bundle.Apply Traversal
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 3000

def brute (b : Data) :=
  (allBits b.k).any (fun w => b.F.sat b.x (b.v++w))

theorem brute_trials (F : Formula) (x v : Bits) (k : ℕ) {B : ℕ}
    (short : (F.input x v k).length ≤ B) :
    (allBits k).length ≤ 2^B ∧
    ∀ w ∈ allBits k, w.length = k ∧
      F.eqs.length + x.length + (v++w).length ≤ B := by
  simp only [Formula.input,Formula.code,List.length_append,unary_length] at short
  refine ⟨by rw [allBits_length]; exact Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  intro w hw
  have e := (allBits_mem w).mp hw
  exact ⟨e,by rw [List.length_append];omega⟩

def lookup (B : ℕ) (large : ℕ → Reader.Parsed → Bool) (q : ℕ) (x t : Bits) :=
  match Reader.result (Reader.scan (x++t)).state with
  | none => false
  | some b =>
    if q ≤ B then brute b.view else large (Prime.Search.rowIndex q) b

theorem unpack (F : Formula) (x v t : Bits) (k : ℕ) :
    let u := F.input x v k ++ t
    ∃ b : Reader.Parsed, Reader.result (Reader.scan u).state = some b ∧
      b.view = ⟨F,x,v,k,t⟩ ∧ (Reader.scan u).steps = u.length+1 := by
  intro u
  have e := (Reader.correct u).trans (parse_ok F x v t k)
  obtain ⟨b,h,ok⟩ := Option.map_eq_some_iff.mp e
  exact ⟨b,h,ok,(Reader.clock u).1⟩

variable {S : Format} {test : ℕ → Bits → Bits → Bool}
    {p : Parameters} {a z d L : ℕ} {A : Algorithm}

def LargeBranch (p : Parameters) (a z d L : ℕ) (A : Algorithm)
    (S : Format) (test : ℕ → Bits → Bits → Bool)
    (large : ℕ → Reader.Parsed → Bool) :=
  ∀ b : Reader.Parsed,
    let u := b.view
    let q := (u.F.input u.x u.v u.k).length
    cutoff p a z L < q → ValidTable S test (Prime.row q) u.w →
    ∃ c : Call, Closing.Valid (cutoff p a z L) L a
      (FlowShop.Game.Projection.Bundle.Apply.overhead a p.A) z d u.F u.x u.v u.k c ∧
      large (Prime.row q) b = c.reply d A

theorem combine {large : ℕ → Reader.Parsed → Bool}
    (run : LargeBranch p a z d L A S test large) :
    Matches p a z d L A S (dispatch S test (lookup (cutoff p a z L) large)) := by
  intro F x v k t q clean
  have ht := cases_iff.mp clean
  rw [dispatch_solve (i:=q) rfl ht.1]
  obtain ⟨b,read,eq,_⟩ := unpack F x v t k
  simp only [lookup,read]
  by_cases short : q ≤ cutoff p a z L
  · let ans := brute ⟨F,x,v,k,t⟩
    refine ⟨.direct ans,⟨?_,le_rfl,trivial⟩,?_⟩
    · rw [Call.direct_reply]
      exact .small short
    · rw [if_pos short,eq,Call.direct_reply]
  have go := run b
  dsimp only at go
  rw [eq] at go
  rw [if_neg short,(Prime.Search.query q).2.1]
  exact go (lt_of_not_ge short) ht
end
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
