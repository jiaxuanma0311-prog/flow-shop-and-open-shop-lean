import RouteMatchingLegal
import UniformWorkCheckDim

namespace SharpFlow.Advice.Eliminate.UniformWork
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply.Work
open MatrixWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D} {I X : Type} [DecidableEq I]

namespace Legal

/-- A little-endian digit view. No candidate depends on the order in
    which the original implementation happened to traverse field vectors. -/
def digit (P z i : ℕ) := z / P^i % P

variable {P : ℕ} [Fact P.Prime]

def values (P : ℕ) (w : Index I) (z : ℕ) (i : I) : ZMod P :=
  (digit P z (w.rank i).val : ℕ)

theorem digit_eq (w : Index I) (z : ℕ) (i : I) :
    (values P w z i).val = digit P z (w.rank i).val :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (Fact.out : P.Prime).pos)

theorem encode_digits (v : I → ZMod P) (xs : List I) :
    ∃ z, z < P^xs.length ∧ ∀ i ∈ xs, digit P z (xs.idxOf i) = (v i).val := by
  induction xs with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨z,bound,get⟩ := ih
    have pos := (Fact.out : P.Prime).pos
    have small := ZMod.val_lt (v x)
    refine ⟨(v x).val + P*z,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ']
      have h := Nat.mul_le_mul_left P (show z+1 ≤ P^xs.length from bound)
      rw [Nat.mul_succ] at h
      omega
    · intro i hi
      by_cases e : x = i
      · subst i
        rw [List.idxOf_cons_self,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt small]
      have mem : i ∈ xs := (List.mem_cons.mp hi).resolve_left (Ne.symm e)
      rw [List.idxOf_cons_ne xs e,digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add]
      exact get i mem

theorem onto (w : Index I) (v : I → ZMod P) :
    ∃ z, z < P^w.items.length ∧ values P w z = v := by
  obtain ⟨z,bound,get⟩ := encode_digits v w.items
  refine ⟨z,bound,funext fun i => ?_⟩
  apply ZMod.val_injective P
  rw [digit_eq]
  exact get i (w.covers i)

def addr (n : ℕ) := seq ((List.range n).map W.nat)

@[simp] theorem addr_length (n : ℕ) : (addr n).list.length = n := by simp [addr]

/-- The three wire positions are explicit list lengths. The six bits
    follow in the order bit, AND, NOT, copy, one, zero. -/
def record (w : Index I) (r : LocalLegal.Record I) :=
  W.pair (.pair (addr (w.rank r.a)) (.pair (addr (w.rank r.b)) (addr (w.rank r.c))))
    (seq [.bit r.bit, .bit r.band, .bit r.bnot, .bit r.copy, .bit r.one, .bit r.zero])

def flag (r : W) (k : ℕ) := (r.snd.list[k]?.getD .nil).ok
def test (P z : ℕ) (r : W) :=
  let a := digit P z r.fst.fst.list.length
  let b := digit P z r.fst.snd.fst.list.length
  let c := digit P z r.fst.snd.snd.list.length
  decide (flag r 0 = true → a*a % P = a) &&
  decide (flag r 1 = true → c = a*b % P) &&
  decide (flag r 2 = true → (b+a)%P = 1) &&
  decide (flag r 3 = true → b = a) &&
  decide (flag r 4 = true → a = 1) &&
  decide (flag r 5 = true → a = 0)

theorem test_eq (w : Index I) (z : ℕ) (r : LocalLegal.Record I) :
    test P z (record w r) = LocalLegal.check (values P w z) r := by
  haveI : Fact (1 < P) := ⟨(Fact.out : P.Prime).one_lt⟩
  apply Bool.eq_iff_iff.mpr
  simp only [test,LocalLegal.check,Bool.and_eq_true,decide_eq_true_eq,eq_sub_iff_add_eq]
  have eq (x y : ZMod P) : x = y ↔ x.val = y.val := (ZMod.val_injective P).eq_iff.symm
  simp only [eq,ZMod.val_add,ZMod.val_mul,ZMod.val_one,ZMod.val_zero,digit_eq,
    flag,record,W.fst,W.snd,list_seq,addr_length]
  rfl

end Legal
end SharpFlow.Advice.Eliminate.UniformWork

