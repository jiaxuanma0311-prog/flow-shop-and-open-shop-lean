import PathPolyEncoded
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open PathWork

namespace Expr
variable (ops : CheckOps m) (e : Env) (h j x i w u d a : ℕ)

theorem half (b : ℕ) : (2:ℕ)^(b+1)/2 = 2^b := by
  rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem different (b : ℕ) : (2:ℕ)^(b+1) ≠ 1 := by
  have := Nat.two_pow_pos b
  rw [pow_succ]
  omega

theorem down : (2:ℕ)^(e.h+(i+1)*e.r) / 2^e.r = 2^(e.h+i*e.r) := by
  rw [Nat.succ_mul,←Nat.add_assoc,pow_add 2 (e.h+i*e.r),Nat.mul_div_cancel _ (by positivity)]

theorem encoded_pre (k y n : ℕ) :
    let c := Cell.initial h k x y j n u
    (pre (arg m)).run (code e c) = coded e (advance e c) := by
  cases k with
  | zero => simp only [pre,cond,is,arg,code,packet,l,r,W.fst,W.snd,Expr.n,lit,one,cons,record,W.ok,decide_true,↓reduceIte,advance]; rfl
  | succ k =>
    cases h with
    | zero => simp only [pre,cond,is,arg,code,packet,l,r,W.fst,W.snd,Expr.n,lit,W.ok,W.nat.injEq,decide_eq_true_eq,Nat.succ_ne_zero,Nat.pow_zero,↓reduceIte,advance]; rfl
    | succ h =>
      simp only [pre,cond,is,arg,code,packet,l,r,W.fst,W.snd,Expr.n,lit,rem,quot,minus,plus,
        times,one,cons,record,W.num,W.nat.injEq,W.ok,decide_eq_true_eq,different,
        Nat.succ_ne_zero,↓reduceIte,half,Nat.add_sub_cancel,advance]
      split <;> rfl

theorem encoded_block :
    let c := Cell.block h j x i u
    (block (lit m (world e)) (arg m)).run (code e c) = coded e (advance e c) := by
  cases j with
  | zero => simp only [block,cond,is,arg,code,packet,l,r,W.fst,W.snd,n,lit,one,cons,W.ok,decide_true,↓reduceIte,advance]; rfl
  | succ j =>
    cases h with
    | zero => simp only [block,cond,is,arg,code,packet,l,r,W.fst,W.snd,n,lit,W.ok,W.nat.injEq,decide_eq_true_eq,Nat.succ_ne_zero,Nat.pow_zero,↓reduceIte,advance]; rfl
    | succ h =>
      cases i with
      | zero =>
        simp only [block,cond,is,arg,code,packet,l,r,W.fst,W.snd,Expr.n,lit,W.ok,
          W.nat.injEq,decide_eq_true_eq,different,Nat.succ_ne_zero,↓reduceIte]
        rfl
      | succ i =>
        simp only [block,cond,is,arg,code,packet,l,r,W.fst,W.snd,Expr.n,lit,W.ok,
          rem,quot,minus,one,cons,record,W.num,W.nat.injEq,decide_eq_true_eq,different,
          Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,world,down]
        rfl

theorem tag_eq :
    let c := Cell.inner h j x i w u d a
    (symbolOf (lit m (world e)) (arg m)).run (code e c) =
      symbol (e.data.get w (a+(2^d-1)+(2^d-1))) := by
  exact symbol_at e.data _ _

theorem step_eq :
    let c := Cell.inner h j x i w u d a
    (follow ops (lit m (world e)) (arg m)).run (code e c) =
      W.nat (jump e w i u (a+(2^d-1)+(2^d-1))) := by
  let c := Cell.inner h j x i w u d a
  change foldWalk (.pair (rel (cube e.data.graphs) i)
    (.pair ((symbolOf (lit m (world e)) (arg m)).run (code e c)).snd
      (.pair (.nat u) (nums (List.range e.t))))) = _
  rw [cube_key,tag_eq]
  exact jump_eq e w i u _

theorem encoded_inner :
    let c := Cell.inner h j x i w u d a
    (inner ops (lit m (world e)) (arg m)).run (code e c) = coded e (advance e c) := by
  have g := step_eq ops e h j x i w u d a
  have f := tag_eq (m:=m) e h j x i w u d a
  dsimp only [lit] at g f
  dsimp only [inner,cond,is,append,one,lit,n,cons,record,l,r,plus,quot,times,minus]
  rw [g,f]
  cases d with
  | zero => simp only [arg,code,packet,W.snd,W.fst,W.num,Nat.pow_zero,Nat.sub_self,Nat.add_zero,
      W.ok,decide_true,↓reduceIte,advance]; rfl
  | succ d =>
    cases j with
    | zero =>
      simp only [arg,code,packet,W.snd,W.fst,W.num,W.ok,W.nat.injEq,decide_eq_true_eq,different,
        ↓reduceIte,advance]
      rfl
    | succ j =>
      cases h with
      | zero =>
        simp only [arg,code,packet,W.snd,W.fst,W.num,W.ok,W.nat.injEq,decide_eq_true_eq,different,
          Nat.succ_ne_zero,Nat.pow_zero,↓reduceIte]
        rfl
      | succ h =>
        simp only [arg,code,packet,W.snd,W.fst,W.num,W.ok,W.nat.injEq,decide_eq_true_eq,different,
          Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,half,symbol,advance]
        split <;> split <;> rfl

theorem encoded (c : Cell) :
    (transition ops).run (.pair (world e) (code e c)) = coded e (advance e c) := by
  cases c with
  | initial => exact encoded_pre (m:=m) e _ _ _ _ _ _ _
  | block => exact encoded_block (m:=m) e _ _ _ _ _
  | inner => exact encoded_inner ops e _ _ _ _ _ _ _ _

end Expr
end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
