import CheckWorkOps
import CheckWorkDim

namespace SharpFlow.Advice.Eliminate.CheckWork

inductive Op where
  | add | mul | lt | ne

def Op.run : Op → Nat → Nat → Nat
  | .add, a, b => a+b
  | .mul, a, b => a*b
  | .lt, a, b => if a < b then 1 else 0
  | .ne, a, b => if a = b then 0 else 1

/-- Fixed first-order code. The only binders are an index for a bounded
sum, and the three index contexts for a matrix product. No function,
oracle or family of circuits occurs in the syntax. -/
inductive Code where
  | num (d : Dim)
  | idx (j : Nat)
  | bit (second : Bool) (a : Code)
  | op (o : Op) (a b : Code)
  | zero (a b c : Code)
  | power (a b : Dim)
  | sum (d : Dim) (a : Code)
  | mat (n m : Dim) (init coeff out : Code)

namespace Code

/-- Index 0 denotes the most recent binder. Coefficients refer to
column, row, layer in that order. -/
def eval (i : Nat) (x w : Bits) : Code → List Nat → Nat
  | .num d, _ => d.val i
  | .idx j, s => s[j]?.getD 0
  | .bit t a, s => input (if t then w else x) (eval i x w a s)
  | .op o a b, s => o.run (eval i x w a s) (eval i x w b s)
  | .zero a b c, s => if eval i x w a s = 0 then eval i x w b s else eval i x w c s
  | .power a b, _ => a.val i ^ b.val i
  | .sum d a, s => total (d.val i) fun j => eval i x w a (j::s)
  | .mat n m a c z, s => product (n.val i) (m.val i)
      (fun q => eval i x w a (q::s))
      (fun k q j => eval i x w c (j::q::k::s))
      (fun j => eval i x w z (j::s))

/-- Sequential implementation. u pays a full input and environment scan.
A sum charges every evaluation and eight operations per slot for index
updates, binding, allocation and addition. Matrix updates include a full
scan of the old vector even for one access. The output dot product uses
the same convention. -/
def work (i u : Nat) : Code → Nat
  | .num d => d.work i + 2
  | .idx j => u+j+2
  | .bit _ a => work i u a + u + 3
  | .op _ a b => work i u a + work i u b + 2
  | .zero a b c => work i u a + work i u b + work i u c + 3
  | .power a b => a.work i + b.work i + 4*(b.val i+1) + 2
  | .sum d a => d.work i + (d.val i+1) * (work i (u+1) a + 8)
  | .mat n m a c z =>
    n.work i + m.work i +
    (m.val i+1) * (work i (u+1) a + 8) +
    (n.val i+1) * ((m.val i+1) * ((m.val i+1) *
        (work i (u+3) c + m.val i + 20))) +
    (m.val i+1) * (work i (u+1) z + m.val i + 12)

/-- Bound for register widths. v bounds the lengths of the bound indices.
A dot product over m entries costs m extra bits in this coarse bound.
Only the old vector, never its square, enters a new linear layer. -/
def width (i v : Nat) : Code → Nat
  | .num d => d.val i + 1
  | .idx _ => v+1
  | .bit _ a => width i v a + 1
  | .op _ a b => width i v a + width i v b + 1
  | .zero a b c => width i v a + width i v b + width i v c + 1
  | .power a b => (a.val i+1) * (b.val i+1) + 1
  | .sum d a => width i (v+d.val i) a + d.val i + 1
  | .mat n m a c z =>
    width i (v+m.val i) a +
      (n.val i+1) * (width i (v+n.val i+m.val i) c + m.val i + 1) +
      width i (v+m.val i) z + m.val i + 1

open Small

theorem work_small (e : Code) {u : Nat → Nat} (h : Small u) :
    Small fun i => work i (u i) e := by
  induction e generalizing u with
  | num d => exact d.work_small.add (const 2)
  | idx j => exact (h.add (const j)).add (const 2)
  | bit _ _ a => exact ((a h).add h).add (const 3)
  | op _ _ _ a b => exact ((a h).add (b h)).add (const 2)
  | zero _ _ _ a b c => exact (((a h).add (b h)).add (c h)).add (const 3)
  | power a b =>
    exact ((a.work_small.add b.work_small).add ((const 4).mul (b.small.add (const 1)))).add
      (const 2)
  | sum d _ a =>
    exact d.work_small.add ((d.small.add (const 1)).mul ((a (h.add (const 1))).add (const 8)))
  | mat n m _ _ _ a c z =>
    have M := m.small.add (const 1)
    have H := h.add (const 1)
    have init := M.mul ((a H).add (const 8))
    have step := M.mul (M.mul (((c (h.add (const 3))).add m.small).add (const 20)))
    have out := M.mul (((z H).add m.small).add (const 12))
    exact (((n.work_small.add m.work_small).add init).add
      ((n.small.add (const 1)).mul step)).add out

theorem width_small (e : Code) {v : Nat → Nat} (h : Small v) :
    Small fun i => width i (v i) e := by
  induction e generalizing v with
  | num d => exact d.small.add (const 1)
  | idx _ => exact h.add (const 1)
  | bit _ _ a => exact (a h).add (const 1)
  | op _ _ _ a b => exact ((a h).add (b h)).add (const 1)
  | zero _ _ _ a b c => exact (((a h).add (b h)).add (c h)).add (const 1)
  | power a b => exact ((a.small.add (const 1)).mul (b.small.add (const 1))).add (const 1)
  | sum d _ a => exact ((a (h.add d.small)).add d.small).add (const 1)
  | mat n m _ _ _ a c z =>
    have H := h.add m.small
    have step := ((c ((h.add n.small).add m.small)).add m.small).add (const 1)
    exact ((((a H).add ((n.small.add (const 1)).mul step)).add (z H)).add m.small).add (const 1)

end Code
end SharpFlow.Advice.Eliminate.CheckWork
