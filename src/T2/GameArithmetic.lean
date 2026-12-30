import T2.GamePrefix
import T2.GameTable
namespace FinalT2.GamePaper.Table
open InterpolationCheck
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 6200

abbrev Kind (q d : ℕ) := ZMod q ⊕ Fin (d+1)
abbrev Node (n q d : ℕ) :=
  (Fin (n+1) × Fin (d+1)) ⊕ (Fin n × Fin (d+2)) ⊕ (Kind q d × Fin (d+2))
abbrev Op (n q d : ℕ) := (Bool × Fin n × Fin (d+1)) ⊕ (Kind q d × Fin (d+1))
variable {q d n : ℕ} [Fact q.Prime]

def box (t : Fin (n+1)) (i : Fin (d+1)) : Node n q d := .inl (t,i)
def pipe (t : Fin n) (i : Fin (d+2)) : Node n q d := .inr (.inl (t,i))
def acc (b : Kind q d) (i : Fin (d+2)) : Node n q d := .inr (.inr (b,i))
def source (i : Fin (d+1)) : Kind q d → Node n q d
  | .inl _ => box (Fin.last n) i
  | .inr _ => acc (.inl i.val) (Fin.last (d+1))
def weight (i : Fin (d+1)) : Kind q d → ZMod q
  | .inl x => x^i.val
  | .inr j => column q i j

def lhs : Op n q d → Node n q d
  | .inl (_,t,i) => box t.castSucc i
  | .inr (k,i) => acc k i.castSucc
def rhs : Op n q d → Node n q d
  | .inl (_,t,i) => pipe t i.castSucc
  | .inr (k,i) => source i k
def dst : Op n q d → Node n q d
  | .inl (false,t,i) => box t.succ i
  | .inl (true,t,i) => pipe t i.succ
  | .inr (k,i) => acc k i.succ
def evaluate : Op n q d → ZMod q → ZMod q → ZMod q
  | .inl (false,_,_), x, y => (2*x.val+y.val : ℕ)
  | .inl (true,_,_), x, y => ((2*x.val+y.val)/q : ℕ)
  | .inr (k,i), x, y => x+y*weight i k

def inputValue (w : Fin n → Bool) (q d : ℕ) : Vec q d :=
  word q d (prefixValue w n)

def term (w : Fin n → Bool) (k : Kind q d) (i : Fin (d+1)) : ZMod q :=
  match k with
  | .inl x => inputValue w q d i * x^i.val
  | .inr j => values (inputValue w q d) i * column q i j

def partialSum (w : Fin n → Bool) (k : Kind q d) (j : ℕ) : ZMod q :=
  ∑ i : Fin (d+1), if i.val < j then term w k i else 0

theorem plus (w : Fin n → Bool) (k : Kind q d) (j : Fin (d+1)) :
    partialSum w k (j.val+1) = partialSum w k j.val + term w k j := by
  have h (i : Fin (d+1)) : (if i.val < j.val+1 then term w k i else 0) =
      (if i.val < j.val then term w k i else 0) + if i = j then term w k j else 0 := by
    by_cases eq : i = j
    · subst i; simp
    have ne : i.val ≠ j.val := mt Fin.ext eq
    by_cases lt : i.val < j.val
    · rw [if_pos (by omega),if_pos lt,if_neg eq,add_zero]
    rw [if_neg (by omega),if_neg lt,if_neg eq,add_zero]
  simp only [partialSum,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem done_eval (w : Fin n → Bool) (x : ZMod q) (d : ℕ) :
    partialSum w (.inl x) (d+1) (d:=d) = atPoint (inputValue w q d) x := by
  unfold partialSum
  exact Finset.sum_congr rfl (fun i _ => if_pos i.isLt)

theorem done_inv (w : Fin n → Bool) (dim : d < q) (i : Fin (d+1)) :
    partialSum w (.inr i) (d+1) (q:=q) = inputValue w q d i := by
  have h := (Finite.injective_iff_surjective.mpr (onto dim))
    (inverse_ok dim (values (inputValue w q d)))
  refine Eq.trans ?_ (congrFun h i)
  unfold partialSum inverse
  exact Finset.sum_congr rfl (fun j _ => if_pos j.isLt)

def state (w : Fin n → Bool) : Node n q d → ZMod q
  | .inl (t,i) => (digit q (prefixValue w t.val) i.val : ℕ)
  | .inr (.inl (t,i)) => (carry q (prefixValue w t.val) (w t).toNat i.val : ℕ)
  | .inr (.inr (k,i)) => partialSum w k i.val

theorem state_step (w : Fin n → Bool) (r : Op n q d) :
    state w (dst r) = evaluate r (state w (lhs r)) (state w (rhs r)) := by
  have hq := (Fact.out : q.Prime).one_lt
  have bit (t : Fin n) : (w t).toNat ≤ 1 := by cases w t <;> decide
  have small (t : Fin n) (i : ℕ) :
      carry q (prefixValue w t.val) (w t).toNat i < q :=
    lt_of_le_of_lt (carry_le hq _ (bit t) _) hq
  rcases r with (⟨(_|_),t,i⟩|⟨k,i⟩)
  · simp only [dst,lhs,rhs,evaluate,box,pipe,state,pref_succ,
      digit_update (Fact.out : q.Prime).pos,ZMod.val_natCast_of_lt (small _ _),
      ZMod.val_natCast_of_lt (digit_lt (Fact.out : q.Prime).pos _ _)]
    apply ZMod.val_injective q
    simp only [ZMod.val_natCast,Nat.mod_mod]
    rfl
  · simp only [dst,lhs,rhs,evaluate,box,pipe,state,Fin.val_succ,
      ZMod.val_natCast_of_lt (small _ _),
      ZMod.val_natCast_of_lt (digit_lt (Fact.out : q.Prime).pos _ _)]
    rfl
  · change partialSum w k (i.val+1) =
      partialSum w k i.val + state w (source i k) * weight i k
    rw [plus]
    cases k with
    | inl => rfl
    | inr j =>
      change _ = _ + partialSum w (.inl (i.val : ZMod q)) (d+1) (d:=d) * _
      rw [done_eval]
      rfl

#print axioms state_step
#print axioms done_inv
end FinalT2.GamePaper.Table
