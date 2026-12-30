import GamePolyFactor
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots CheckWork
namespace Weights
variable {L : Class} {m : Native L}

def fold (q x i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (fold q x i k * term q x i k) % (if q=0 then 1 else q)

theorem fold_bound (q x i k : ℕ) : fold q x i k ≤ q+1 := by
  cases k
  · simp [fold]
  · rw [fold]
    split
    · exact (Nat.mod_lt _ (by decide : 0 < 1)).le.trans (Nat.le_add_left 1 q)
    · exact (Nat.mod_lt _ (by omega : 0 < q)).le.trans (Nat.le_succ _)

theorem fold_poly (ops : CheckOps m) {Q X I D : W → W}
    (q : m.poly Q) (x : m.poly X) (i : m.poly I) (d : m.poly D) :
    m.poly (fun w => .nat (fold (Q w).list.length (X w).num (I w).num (D w).list.length)) := by
  let run := fun w k => W.nat (fold (Q w).list.length (X w).num (I w).num k)
  have v := term_poly (pre (pre q)) (pre (pre x)) (pre (pre i)) (m.right (m.left m.identity))
  have dim := m.len (pre (pre q))
  have div := m.branch (m.eq dim (m.const (.nat 0))) (m.const (.nat 1)) dim
  have step := m.mod (m.mul (m.right m.identity) v) div
  refine ops.loop (n:=fun w => (D w).list.length) (F:=run)
    (Small.par.add (Small.const 4)) (m.pair d q) (m.len d) (m.const (.nat 1)) step ?_ ?_
  · intro w k _
    simp only [run,Sparse.pref,Sparse.suff,W.ok,decide_eq_true_eq,W.nat.injEq]
    by_cases h : (Q w).list.length = 0 <;> simp only [fold,h,if_true,if_false,W.num]
  · intro w k _
    have h := (Nat.log2_le_self _).trans (fold_bound (Q w).list.length (X w).num (I w).num k)
    have dg := (D w).len_bound
    have qg := (Q w).len_bound
    simp only [run,W.mass]
    omega

theorem fold_cast {q : ℕ} [Fact q.Prime] (x : ZMod q) (i n : ℕ) :
    (fold q x.val i n : ZMod q) =
      ∏ j ∈ Finset.range n, (term q x.val i j : ZMod q) := by
  induction n with
  | zero => simp [fold]
  | succ k ih =>
    rw [fold,if_neg (NeZero.ne q),Finset.prod_range_succ,←ih,←Nat.cast_mul]
    exact (ZMod.val_injective q) (by simp only [ZMod.val_natCast,Nat.mod_mod])

theorem direct {M : Bundle} {u a h : ℕ} (r : M.Input u a h) (hu : 16 ≤ u)
    (x : ZMod r.q) (i : Fin (r.d+1)) :
    fold r.q x.val i.val (r.d+1) = (r.direct hu i x).val := by
  have lt : r.d < r.q := (show r.d < u ^ 4 by have := r.ds; omega).trans_le
    ((Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 4 ≤ 8)).trans r.pr)
  have small : fold r.q x.val i.val (r.d+1) < r.q := by
    rw [fold,if_neg (NeZero.ne r.q)]
    exact Nat.mod_lt _ (NeZero.pos _)
  rw [←ZMod.val_natCast_of_lt small,fold_cast,
    ←Fin.prod_univ_eq_prod_range (fun j => (term r.q x.val i.val j : ZMod r.q)) (r.d+1)]
  apply congrArg ZMod.val
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),show (term r.q x.val i.val i.val : ZMod r.q)=1 by simp [term],one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have ne : i.val ≠ j.val := fun t => (Finset.mem_erase.mp hj).1 (Fin.ext t.symm)
  exact term_cast x (i.isLt.trans_le lt) (j.isLt.trans_le lt) ne

end Weights

end SharpFlow.Advice.Eliminate.GamePoly
