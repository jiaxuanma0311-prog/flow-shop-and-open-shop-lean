import GapGameTrackOutput

namespace SharpFlow.Advice.Eliminate.Closing.Track
noncomputable section
open scoped Classical

/-- General finite-state local rule. The four inputs of start are the
data bit, origin flag, split flag and end flag. The input bit is false
past the end. No distinguished blank state or fixed halting state is
needed, since only the two observed tracks must stabilize. -/
structure Tape (Q : Type) where
  start : Bool → Bool → Bool → Bool → Q
  update : (Move → Q) → Q
  out : Q → Bool × Bool

namespace Tape
variable {Q : Type} (A : Tape Q)

def run (q n : ℕ) (x : Bits) : ℕ → ℕ → Q
  | 0,i => A.start (atBit x i) (decide (i = 0)) (decide (i = q)) (decide (i = n))
  | t+1,i => A.update (fun d => run q n x t (d.index i))

abbrev Channel (Q : Type) := Fin 5 ⊕ (Bool ⊕ Q)

def initial : Channel Q → Init
  | .inl j =>
    if j = 0 then .input else if j = 1 then .origin else if j = 2 then .split
    else if j = 3 then .last else .bit true
  | .inr _ => .bit false

def code (s : Q) : Channel Q → Bool
  | .inl _ => false
  | .inr (.inl false) => (A.out s).1
  | .inr (.inl true) => (A.out s).2
  | .inr (.inr z) => decide (s = z)

def decode (v : Channel Q → Bool) : Q :=
  if h : ∃ s, v (.inr (.inr s)) = true then Classical.choose h
  else A.start false false false false

theorem decode_code (s : Q) : A.decode (A.code s) = s := by
  have h : ∃ t, A.code s (.inr (.inr t)) = true := ⟨s,decide_eq_true rfl⟩
  rw [decode,dif_pos h]
  exact (of_decide_eq_true (Classical.choose_spec h)).symm

/-- First initialize one state per position from raw bits. Later the
neighbours' state indicators determine the next local state. -/
def fresh (v : Move × Channel Q → Bool) : Q :=
  if v (.stay,.inl 4) then
    A.start (v (.stay,.inl 0)) (v (.stay,.inl 1)) (v (.stay,.inl 2)) (v (.stay,.inl 3))
  else A.update (fun d => A.decode (fun k => v (d,k)))

def bits : Rule (Channel Q) where
  input := initial
  update := fun k v => A.code (A.fresh v) k
  leftOut := .inr (.inl false)
  rightOut := .inr (.inl true)

theorem encode (q n : ℕ) (x : Bits) (t i : ℕ) :
    A.bits.state q n x (t+1) i = A.code (A.run q n x t i) := by
  induction t generalizing i with
  | zero =>
    funext k
    rw [Rule.state]
    change A.code (A.fresh _) k = _
    rw [fresh,if_pos (by rfl)]
    rfl
  | succ t ih =>
    funext k
    rw [Rule.state]
    change A.code (A.fresh _) k = _
    have vp (d : Move) : A.bits.state q n x (t+1) (d.index i) = A.code (A.run q n x t (d.index i)) :=
      ih _
    have stale (s : Q) : A.code s (.inl 4) = false := rfl
    simp only [fresh,vp,stale,Bool.false_eq_true,if_false,decode_code,run]

def Stable (q n : ℕ) (x : Bits) (T : ℕ) (p : ℕ × ℕ) :=
  p.1 < 2^T ∧ p.2 < 2^T ∧ ∀ s ≥ T, ∀ i,
    A.out (A.run q n x s i) = (p.1.testBit i,p.2.testBit i)

theorem encode_output {q n T : ℕ} {x : Bits} {p : ℕ × ℕ} (h : A.Stable q n x T p) :
    A.bits.Stable q n x (T+1) p := by
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ T)
  refine ⟨h.1.trans_le grow,h.2.1.trans_le grow,?_⟩
  rintro (_|t) ht i
  · omega
  rw [encode]
  exact ⟨congrArg Prod.fst (h.2.2 t (by omega) i),congrArg Prod.snd (h.2.2 t (by omega) i)⟩

variable [Fintype Q]

def degree (Q : Type) [Fintype Q] (c : ℕ) := Rule.exponent (Channel Q) (c+1)

theorem padded {q n c : ℕ} {x : Bits} {p : ℕ × ℕ} (h : A.Stable q n x ((q+2)^c) p) :
    A.bits.compile.outputs q n ((q+2)^degree Q c) x p := by
  apply A.bits.simulate_output q n x (A.encode_output h)
  apply le_trans _ (Rule.clock q (c+1))
  apply Nat.mul_le_mul_left
  rw [pow_succ]
  have pos : 0 < (q+2)^c := Nat.pow_pos (by omega)
  nlinarith

theorem correct {q n c : ℕ} {x : Bits} {p : ℕ × ℕ} (h : A.Stable q n x ((q+2)^c) p) :
    (A.bits.compile.circuit q n ((q+2)^degree Q c)).run (read [] x) = decide (p.1 ≤ p.2) :=
  A.bits.compile.correct (Nat.pow_pos (by omega)) (A.padded h)

#print axioms padded
#print axioms correct
end Tape
end
end SharpFlow.Advice.Eliminate.Closing.Track
