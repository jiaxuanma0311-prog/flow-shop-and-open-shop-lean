import PathPolyWalk
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open PathWork

/-- The second, sixth and (in a tile) ninth fields are powers. Their
    successors are obtained by halving or dividing by the row radix. -/
def packet (tag h j x n q u w d a : W) :=
  W.pair (.pair (.pair tag h) (.pair j x)) (.pair (.pair n q) (.pair (.pair u w) (.pair d a)))

def code (e : Env) : Cell → W
  | .initial h k x y j n u => packet (.nat 0) (.nat (2^h)) (.nat j) (.nat x)
      (.nat n) (.nat (2^(e.h+n*e.r))) (.nat u) (.nat k) (.nat y) (.nat 0)
  | .block h j x n u => packet (.nat 1) (.nat (2^h)) (.nat j) (.nat x)
      (.nat n) (.nat (2^(e.h+n*e.r))) (.nat u) (.nat 0) (.nat 0) (.nat 0)
  | .inner h j x i w u d a => packet (.nat 2) (.nat (2^h)) (.nat j) (.nat x)
      (.nat i) (.nat (2^(e.h+i*e.r))) (.nat u) (.nat w) (.nat (2^d)) (.nat a)

def world (e : Env) := W.pair (encode e.data)
  (.pair (.nat (2^e.g)) (.pair (.nat (2^e.r)) (nums (List.range e.t))))

def coded (e : Env) (cs : List Cell) := seq (cs.map (code e))

structure Expr (m : Native D) where
  run : W → W
  poly : m.poly run

namespace Expr
def arg (m : Native D) : Expr m := ⟨_,m.identity⟩
def lit (m : Native D) (c : W) : Expr m := ⟨_,m.const c⟩
def n (m : Native D) (c : ℕ) := lit m (.nat c)
def l (v : Expr m) : Expr m := ⟨_,m.left v.poly⟩
def r (v : Expr m) : Expr m := ⟨_,m.right v.poly⟩
def plus (v u : Expr m) : Expr m := ⟨_,m.add v.poly u.poly⟩
def minus (v u : Expr m) : Expr m := ⟨_,m.sub v.poly u.poly⟩
def times (v u : Expr m) : Expr m := ⟨_,m.mul v.poly u.poly⟩
def quot (v u : Expr m) : Expr m := ⟨_,m.div v.poly u.poly⟩
def rem (v u : Expr m) : Expr m := ⟨_,m.mod v.poly u.poly⟩
def cond (v w z : Expr m) : Expr m := ⟨_,m.branch v.poly w.poly z.poly⟩
def is (v : Expr m) (i : ℕ) : Expr m := ⟨_,m.eq v.poly (m.const (.nat i))⟩
def cons (v u : Expr m) : Expr m := ⟨_,m.pair v.poly u.poly⟩
def one (v : Expr m) := v.cons (lit m .nil)
def append (v u : Expr m) : Expr m := ⟨_,m.cat v.poly u.poly⟩
def get (v k d : Expr m) : Expr m := ⟨_,m.key v.poly k.poly d.poly⟩
def record (tag h j x i q u w d a : Expr m) : Expr m :=
  ⟨fun s => packet (tag.run s) (h.run s) (j.run s) (x.run s) (i.run s)
    (q.run s) (u.run s) (w.run s) (d.run s) (a.run s),
    m.pair (m.pair (m.pair tag.poly h.poly) (m.pair j.poly x.poly))
      (m.pair (m.pair i.poly q.poly)
      (m.pair (m.pair u.poly w.poly) (m.pair d.poly a.poly)))⟩
def pre (s : Expr m) :=
  let h := s.l.l.r
  let j := s.l.r.l
  let x := s.l.r.r
  let i := s.r.l.l
  let q := s.r.l.r
  let u := s.r.r.l.l
  let k := s.r.r.l.r
  let y := s.r.r.r.l
  let z := n m 0
  let b := n m 1
  let t := n m 2
  let left := record z (h.quot t) j (t.times x) i q u (k.minus b) (y.quot t) z
  let right := record z (h.quot t) j ((t.times x).plus b) i q u k (y.quot t) z
  (k.is 0).cond (record b h j x i q u z z z).one
    ((h.is 1).cond (lit m .nil) (((y.rem t).is 1).cond right.one left.one))

def block (v s : Expr m) :=
  let h := s.l.l.r
  let j := s.l.r.l
  let x := s.l.r.r
  let i := s.r.l.l
  let q := s.r.l.r.quot v.r.r.l
  let u := s.r.r.l.l
  let empty := lit m .nil
  let y := record (n m 2) h j x (i.minus (n m 1)) q (u.rem q) (u.quot q) v.r.l (n m 0)
  (j.is 0).cond s.one ((h.is 1).cond empty ((i.is 0).cond empty y.one))

def symbolOf (v s : Expr m) :=
  let w := s.r.r.l.r
  let b := s.r.r.r.l.minus (n m 1)
  let k := (s.r.r.r.r.plus b).plus b
  let table := v.l.l.get w (lit m .nil)
  Expr.mk (fun u => key (table.run u) (k.run u).num (symbol ((true,true),#[])))
    (m.key table.poly k.poly (m.const (symbol ((true,true),#[]))))

def follow (ops : CheckOps m) (v s : Expr m) : Expr m :=
  let layer := v.l.r.get s.r.l.l (lit m .nil)
  let payload := layer.cons ((symbolOf v s).r.cons (s.r.r.l.l.cons v.r.r.r))
  ⟨fun u => foldWalk (payload.run u),m.compose payload.poly (poly_walk ops)⟩

def inner (ops : CheckOps m) (v s : Expr m) :=
  let h := s.l.l.r
  let j := s.l.r.l
  let x := s.l.r.r
  let i := s.r.l.l
  let q := s.r.l.r
  let u := s.r.r.l.l
  let w := s.r.r.l.r
  let d := s.r.r.r.l
  let a := s.r.r.r.r
  let z := n m 0
  let b := n m 1
  let t := n m 2
  let empty := lit m .nil
  let go := (record b h j x i q (follow ops v s) z z z).one
  let flag := (symbolOf v s).l
  let left := record t (h.quot t) (j.minus b) (t.times x) i q u w (d.quot t) (a.plus (d.minus b))
  let right := record t (h.quot t) j ((t.times x).plus b) i q u w (d.quot t) a
  let children := (flag.l.cond left.one empty).append (flag.r.cond right.one empty)
  (d.is 1).cond go ((j.is 0).cond go ((h.is 1).cond empty children))

def transition (ops : CheckOps m) :=
  let v := (arg m).l
  let s := (arg m).r
  let tag := s.l.l.l
  (tag.is 0).cond s.pre ((tag.is 1).cond (block v s) (inner ops v s))

def result (m : Native D) :=
  let s := (arg m).r
  let h := s.l.l.r
  let x := s.l.r.r
  let u := s.r.r.l.l
  (x.times h).plus (u.rem h)

end Expr
end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
