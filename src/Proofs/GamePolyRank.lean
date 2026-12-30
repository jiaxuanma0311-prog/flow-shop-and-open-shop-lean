import GamePolyIndex
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

namespace Rank
variable {A B : Type}
theorem prod_at {xs : List A} {ys : List B} {x : A} {y : B} {i j : ℕ}
    (h : xs[i]? = some x) (g : ys[j]? = some y) :
    (xs ×ˢ ys)[i*ys.length+j]? = some (x,y) := by
  have jt : j < ys.length := (List.getElem?_eq_some_iff.mp g).choose
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    have e : (a::xs) ×ˢ ys = ys.map (Prod.mk a) ++ (xs ×ˢ ys) := rfl
    rw [e]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by simpa using jt),
        List.getElem?_map,g]
      rfl
    | succ i =>
      have big : (ys.map (Prod.mk a)).length ≤ (i+1)*ys.length+j := by
        rw [List.length_map,Nat.succ_mul]
        omega
      rw [List.getElem?_append_right big,List.length_map,Nat.succ_mul,
        show i*ys.length+ys.length+j-ys.length=i*ys.length+j by omega]
      exact ih h

variable [DecidableEq A] [DecidableEq B]

theorem entry (I : Work.Index A) (x : A) : I.items[idx I x]? = some x := by
  rw [List.getElem?_eq_getElem (idx_lt _ _)]
  exact congrArg some (I.rank.symm_apply_apply x)

@[simp] theorem prod (I : Work.Index A) (J : Work.Index B) (x : A) (y : B) :
    idx (I.prod J) (x,y) = idx I x * J.items.length + idx J y :=
  idx_eq _ _ _ (prod_at (entry I x) (entry J y))

@[simp] theorem present (I : Work.Index A) (x : A) :
    idx I.opt (some x) = idx I x + 1 := by
  apply idx_eq
  rw [Work.Index.opt,List.getElem?_cons_succ,List.getElem?_map,entry]
  rfl

@[simp] theorem absent (I : Work.Index A) : idx I.opt none = 0 :=
  idx_eq _ _ 0 rfl

end Rank

end SharpFlow.Advice.Eliminate.GamePoly
