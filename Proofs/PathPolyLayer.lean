import PathPolyBase
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open PathWork

structure Env where
  data : Input
  g : ℕ
  t : ℕ
  h : ℕ
  r : ℕ

inductive Cell where
  | initial (h k x y j n u : ℕ)
  | block (h j x n u : ℕ)
  | inner (h j x i w u d off : ℕ)

variable (e : Env)

def answer : Cell → List ℕ
  | .initial h k x y j n u =>
    (traverse e.data e.g e.t e.h e.r n (prefixPlan j h k x y) u).xs
  | .block h j x n u =>
    (traverse e.data e.g e.t e.h e.r n (plant h j x) u).xs
  | .inner h j x i w u d off =>
    (tile (e.data.get w) (e.data.move i) u e.t
      (traverse e.data e.g e.t e.h e.r i) d off (plant h j x)).xs

def jump (w i u off : ℕ) :=
  walk (e.data.move i) (e.data.get w off).2 e.t 0 u

def advance : Cell → List Cell
  | .initial h 0 x _ j n u => [.block h j x n u]
  | .initial 0 (_+1) _ _ _ _ _ => []
  | .initial (h+1) (k+1) x y j n u =>
    if y%2 = 1 then [.initial h (k+1) (2*x+1) (y/2) j n u]
    else [.initial h k (2*x) (y/2) j n u]
  | .block h 0 x n u => [.block h 0 x n u]
  | .block 0 (_+1) _ _ _ => []
  | .block (_+1) (_+1) _ 0 _ => []
  | .block (h+1) (j+1) x (i+1) u =>
    let q := 2^(e.h+i*e.r)
    [.inner (h+1) (j+1) x i (u/q) (u%q) e.g 0]
  | .inner h j x i w u 0 off => [.block h j x i (jump e w i u off)]
  | .inner h 0 x i w u (d+1) off =>
    let m := 2^(d+1)-1
    [.block h 0 x i (jump e w i u (off+m+m))]
  | .inner 0 (_+1) _ _ _ _ (_+1) _ => []
  | .inner (h+1) (j+1) x i w u (d+1) off =>
    let m := 2^(d+1)-1
    let flag := (e.data.get w (off+m+m)).1
    (if flag.1 then [.inner h j (2*x) i w u d (off+m)] else []) ++
    (if flag.2 then [.inner h (j+1) (2*x+1) i w u d off] else [])

theorem trivial_leaf (h x i u : ℕ) :
    (traverse e.data e.g e.t e.h e.r i (.leaf h x) u).xs = [x*2^h+u%2^h] := by
  cases i <;> rfl

theorem trivial_cut (i u : ℕ) : (traverse e.data e.g e.t e.h e.r i .cut u).xs = [] := by
  cases i <;> rfl

theorem keeps (c : Cell) : (advance e c).flatMap (answer e) = answer e c := by
  cases c with
  | initial h k x y j n u =>
    cases k with
    | zero => simp only [advance,List.flatMap_singleton,answer,prefixPlan]
    | succ k =>
      cases h with
      | zero => simp only [advance,List.flatMap_nil,answer,prefixPlan,trivial_cut]
      | succ h =>
        rw [advance,answer,prefixPlan]
        split <;> simp only [List.flatMap_singleton,answer]
  | block h j x n u =>
    cases j with
    | zero => rw [advance,List.flatMap_singleton]
    | succ j =>
      cases h with
      | zero => simp only [advance,List.flatMap_nil,answer,plant,trivial_cut]
      | succ h =>
        cases n <;> simp only [advance,List.flatMap_nil,List.flatMap_singleton,answer,plant]
        · rfl
        · rfl
  | inner h j x i w u d off =>
    cases d with
    | zero => simp only [advance,List.flatMap_singleton,answer];rfl
    | succ d =>
      cases j with
      | zero =>
        simp only [advance,List.flatMap_singleton,answer,plant,trivial_leaf]
        rfl
      | succ j =>
        cases h with
        | zero => rfl
        | succ h =>
          simp only [advance,List.flatMap_append,answer,plant,tile,Work.join,Work.add]
          split <;> split <;> simp only [List.flatMap_singleton,List.flatMap_nil,answer]

def rank : Cell → ℕ
  | .initial h _ _ _ _ n _ => 3*h+2*n+3
  | .block _ 0 _ _ _ => 0
  | .block h (_+1) _ n _ => 3*h+2*n+1
  | .inner h _ _ i _ _ _ _ => 3*h+2*i+2

def branch (s : List Cell) := s.flatMap (advance e)
def levels (start : Cell) : ℕ → List Cell
  | 0 => [start]
  | k+1 => branch e (levels start k)

theorem conserve (c : Cell) (k : ℕ) : (levels e c k).flatMap (answer e) = answer e c := by
  induction k with
  | zero => simp [levels]
  | succ k ih =>
    rw [levels,branch,List.flatMap_assoc]
    simp only [keeps]
    exact ih

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
