import GapGameRows

namespace FlowShop.Game.Projection.Bundle.Input

open Classical Polynomial
noncomputable section
variable {M : Bundle} {u b h : ℕ} (r : M.Input u b h) (hu : 16 ≤ u)

/-- The decoder only needs to expose its systematic symbol digits. The
    same linear formula converts them to evaluations for all edges. -/
theorem weights : ∃ W : Fin (r.d+1) → ZMod r.q → ZMod r.q, ∀ a k,
    (∑ i, r.digits a i * W i k) = ((r.coding hu).code a).eval k := by
  let pts (i : Fin (r.d+1)) := (i.val : ZMod r.q)
  have lt : r.d < r.q := (show r.d < u ^ 4 by have := r.ds; omega).trans_le
    ((Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 4 ≤ 8)).trans r.pr)
  have distinct : Function.Injective pts := by
    intro i j he
    have eq := congrArg ZMod.val he
    unfold pts at eq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt lt),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt lt)] at eq
    exact Fin.ext eq
  let unit (i j : Fin (r.d+1)) : ZMod r.q := if i = j then 1 else 0
  let f (i) := Interpolation.poly ((Interpolation.onto pts distinct (unit i)).choose)
  have fe (i j) : (f i).eval (pts j) = unit i j :=
    congrFun ((Interpolation.onto pts distinct (unit i)).choose_spec) j
  refine ⟨fun i k => (f i).eval k,?_⟩
  intro a k
  let g := ∑ i, C (r.digits a i) * f i
  have fold (x) : g.eval x = ∑ i, r.digits a i * (f i).eval x := by
    change evalRingHom x (∑ i, C (r.digits a i) * f i) = _
    rw [map_sum]
    simp
  have same (j) : g.eval (pts j) = ((r.coding hu).code a).eval (pts j) := by
    rw [fold,show ((r.coding hu).code a).eval (pts j) = r.digits a j from
      (r.coding hu).systematic a j]
    simp [fe,unit]
  have deg : g.natDegree ≤ r.d := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (Interpolation.small _)
  have eq : g = (r.coding hu).code a := by
    by_contra ne
    have sub : Finset.univ.image pts ⊆ (g - (r.coding hu).code a).roots.toFinset := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots (sub_ne_zero.mpr ne), IsRoot, Polynomial.eval_sub]
      exact sub_eq_zero.mpr (same i)
    have bd := (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_sub_le _ _).trans (max_le deg ((r.coding hu).short a)))))
    rw [Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_fin] at bd
    omega
  rw [← fold,eq]

def weight := (r.weights hu).choose

def subtotal (a : r.A) (k : ZMod r.q) (n : ℕ) : ZMod r.q :=
  ∑ i ∈ Finset.range n, if hi : i < r.d+1 then
    r.digits a ⟨i,hi⟩ * r.weight hu ⟨i,hi⟩ k else 0

theorem start (a k) : r.subtotal hu a k 0 = 0 := by simp [subtotal]

theorem add (a k) (i : Fin (r.d+1)) :
    r.subtotal hu a k (i.val+1) =
      r.subtotal hu a k i.val + r.digits a i * r.weight hu i k := by
  unfold subtotal
  rw [Finset.sum_range_succ,dif_pos i.isLt]

theorem finish (a k) :
    r.subtotal hu a k (r.d+1) = ((r.coding hu).code a).eval k := by
  rw [← (r.weights hu).choose_spec a k,Finset.sum_fin_eq_sum_range]
  rfl

#print axioms finish
end
end FlowShop.Game.Projection.Bundle.Input
