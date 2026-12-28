import GapGameWorkBuildStep

namespace FlowShop.Game.Projection.Bundle.Input
open Polynomial
set_option maxHeartbeats 1200000
variable {M : Bundle} {u b h : ℕ} (r : M.Input u b h) (hu : 16 ≤ u)

/-- The Lagrange coefficients. Computing one column uses d field
    factors per row. No enumeration of all polynomials is needed. -/
def direct (_hu : 16 ≤ u) (i : Fin (r.d+1)) (x : ZMod r.q) :=
  ∏ j ∈ Finset.univ.erase i, (x - j.val) / ((i.val : ZMod r.q) - j.val)

theorem direct_eq (a : r.A) (k : ZMod r.q) :
    (∑ i, r.digits a i * r.direct hu i k) = ((r.coding hu).code a).eval k := by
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
  let f (i : Fin (r.d+1)) : Polynomial (ZMod r.q) :=
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (pts j)) * C ((pts i - pts j)⁻¹)
  have fd (i) : (f i).natDegree ≤ r.d := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1
      (fun j _ => (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _))).trans ?_)
    simp [Finset.card_erase_of_mem]
  have formula (i : Fin (r.d+1)) (x : ZMod r.q) :
      (f i).eval x = ∏ j ∈ Finset.univ.erase i, (x - pts j) / (pts i - pts j) := by
    simp only [f, eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, eval_X, eval_C,
      div_eq_mul_inv]
  have fe (i j) : (f i).eval (pts j) = unit i j := by
    rw [formula]
    by_cases e : i = j
    · subst j
      rw [show unit i i = 1 by simp [unit]]
      apply Finset.prod_eq_one
      intro l hl
      exact div_self (sub_ne_zero.mpr (fun eq =>
        (Finset.mem_erase.mp hl).1 (distinct eq.symm)))
    · rw [show unit i j = 0 by simp [unit,e]]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm e,Finset.mem_univ j⟩)
        (by simp)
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
    (natDegree_C_mul_le _ _).trans (fd i)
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
  rw [← eq,fold]
  simp only [formula,direct,pts]

def running (a : r.A) (k : ZMod r.q) (n : ℕ) : ZMod r.q :=
  ∑ i ∈ Finset.range n, if hi : i < r.d+1 then
    r.digits a ⟨i,hi⟩ * r.direct hu ⟨i,hi⟩ k else 0

theorem start_direct (a k) : r.running hu a k 0 = 0 := by simp [running]

theorem add_direct (a k) (i : Fin (r.d+1)) :
    r.running hu a k (i.val+1) =
      r.running hu a k i.val + r.digits a i * r.direct hu i k := by
  unfold running
  rw [Finset.sum_range_succ,dif_pos i.isLt]

theorem finish_direct (a k) :
    r.running hu a k (r.d+1) = ((r.coding hu).code a).eval k := by
  rw [← r.direct_eq hu a k,Finset.sum_fin_eq_sum_range]
  rfl


#print axioms direct_eq
end FlowShop.Game.Projection.Bundle.Input
