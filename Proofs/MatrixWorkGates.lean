import MatrixWorkRows
namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

open LocalWires
variable {E X Y H S I J K : Type} [Field K] {d n : ℕ}
    {G : Projection E X Y H S} (B : G.LocalWires K I J)
    (c : X → Gates I)

def localTape (a : Fin n) (i : I) : Tape n d I := some (a,none,i)

def liftGates [DecidableEq I] (o : I) (d : ℕ) (x : Fin n → X) (w : Index I) :
    Gates (Tape n d I) where
  bit z := (List.finRange n).any fun a => w.items.any fun i =>
    decide (z = localTape a i) && (c (x a)).bit i
  band z u v := (List.finRange n).any fun a => w.items.any fun i =>
    w.items.any fun j => w.items.any fun k =>
    decide (z = localTape a i) && decide (u = localTape a j) &&
      decide (v = localTape a k) && (c (x a)).band i j k
  bnot z u := (List.finRange n).any fun a => w.items.any fun i =>
    w.items.any fun j => decide (z = localTape a i) && decide (u = localTape a j) &&
      (c (x a)).bnot i j
  copy z u := (List.finRange n).any fun a => w.items.any fun i =>
    w.items.any fun j => decide (z = localTape a i) && decide (u = localTape a j) &&
      (c (x a)).copy i j
  one z := (List.finRange n).any fun a => w.items.any fun i =>
    decide (z = localTape a i) && ((c (x a)).one i || decide (i = o))
  zero z := (List.finRange n).any fun a => w.items.any fun i =>
    decide (z = localTape a i) && (c (x a)).zero i

theorem lift_ok [DecidableEq I] (ok : ∀ x, (c x).Correct (B.C x))
    (x : Fin n → X) (w : Index I) :
    (liftGates c B.o d x w).Correct (B.circuit d x) := by
  constructor <;> intros <;>
    simp only [liftGates,LocalWires.circuit,List.any_eq_true,List.mem_finRange,w.covers,
      true_and,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff,and_assoc,
      (ok _).bit,(ok _).band,(ok _).bnot,(ok _).copy,(ok _).one,(ok _).zero] <;>
    rfl

def tape (n d : ℕ) (x : Index I) : Index (Tape n d I) :=
  let l := Index.fin d
  optional ((Index.fin n).prod ((optional (l.prod l)).prod x))

def pins (n d : ℕ) (x : Index I) (y : Index J) : Index (Readout n d I J) :=
  optional ((Index.fin n).prod (either y ((Index.fin d).prod x)))

def number [DecidableEq E] [DecidableEq X] (e : Index E) (f : E → X)
    (h : ∀ x, (e.fibre f x).items.length ≤ d) (a : E) : Fin d :=
  let i := (e.fibre f (f a)).rank ⟨a,rfl⟩
  ⟨i.val,i.isLt.trans_le (h _)⟩

theorem unique [DecidableEq E] [DecidableEq X] (e : Index E) (f : E → X)
    (h : ∀ x, (e.fibre f x).items.length ≤ d)
    (a b : E) (eq : f a = f b) (z : number e f h a = number e f h b) : a = b := by
  have aux (x : X) (hh : f a = x) :
      (number e f h a).val = ((e.fibre f x).rank ⟨a,hh⟩).val := by subst x; rfl
  exact congrArg Subtype.val ((e.fibre f (f b)).rank.injective
    (Fin.ext ((aux _ eq).symm.trans (congrArg Fin.val z))))

def ports [DecidableEq E] [DecidableEq X] [DecidableEq Y] (e : Index E)
    (hl : ∀ x, (e.fibre G.left x).items.length ≤ d)
    (hr : ∀ y, (e.fibre G.right y).items.length ≤ d) : G.Ports d :=
  ⟨number e G.left hl,number e G.right hr,unique e G.left hl,unique e G.right hr⟩

def readPin (p : G.Ports d) (e : Fin n → E) : Readout n d I J → Tape n d I
  | none => none
  | some (a,.inl j) => some (a,none,B.out (e a) j)
  | some (a,.inr (q,i)) => if q = p.r (e a) then some (a,none,i)
    else some (a,some (p.l (e a),q),i)

theorem readPin_eq (p : G.Ports d) (e : Fin n → E) : readPin B p e = B.index p e := by
  funext u; rcases u with _|⟨a,j|q⟩ <;> rfl


open SharpFlow.Advice SharpFlow.Advice.Eliminate

variable {t b h z k : ℕ} [Fact (t+1).Prime] {F : Formula} {u v : Bits}
  (g : Compact F u v k t b h z) [DecidableEq g.M.E] [DecidableEq g.M.X]
  [DecidableEq g.M.Y]

def numbered (e : Index g.M.E) : g.M.game.Ports g.D :=
  ports e (fun x => by
    rw [Index.size]
    convert g.chain.sizes.1 x using 1; congr!)
    (fun y => by
      rw [Index.size]
      have bound := (g.chain.sizes.2 y).trans (Nat.pow_le_pow_right g.chain.positive
        (show 24 ≤ 32*b by have := g.chain.large; omega))
      convert bound using 1; congr!)

def orderTape [DecidableEq g.wires.I] (w : Index g.wires.I) : LinearOrder g.Tape :=
  LinearOrder.lift' (tape (4*z) g.D w).rank (tape (4*z) g.D w).rank.injective

end MatrixWork
