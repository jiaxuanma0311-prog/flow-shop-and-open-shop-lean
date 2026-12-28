import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_nn (p) : 0 ≤ ind p := by unfold ind; split <;> simp
theorem ind_le (p) : ind p ≤ 1 := by unfold ind; split <;> simp
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases a : p
  · simp [ind,a,h a]
  · simpa [ind,a] using ind_nn q

noncomputable def cardR (U : Type) [Fintype U] := (Fintype.card U : ℝ)
theorem card_pos (U : Type) [Fintype U] [Nonempty U] : 0 < cardR U :=
  Nat.cast_pos.mpr Fintype.card_pos

noncomputable def avg {U : Type} [Fintype U] (f : U → ℝ) := (∑ u, f u) / cardR U
section Avg
variable {U D : Type} [Fintype U] [Nonempty U] [Fintype D]
theorem avg_const (r : ℝ) : avg (fun _ : U => r) = r := by
  have hn := (card_pos U).ne'
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change cardR U * r / cardR U = r
  field_simp
theorem avg_mono {f g : U → ℝ} (h : ∀ u, f u ≤ g u) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u _ => h u)) (card_pos U).le
theorem avg_strict {f g : U → ℝ} (h : ∀ u, f u < g u) : avg f < avg g :=
  (div_lt_div_iff_of_pos_right (card_pos U)).mpr
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => h u))
omit [Nonempty U] in
theorem avg_add (f g : U → ℝ) :
    avg (fun u => f u + g u) = avg f + avg g := by simp [avg,Finset.sum_add_distrib,add_div]
omit [Nonempty U] in
theorem avg_sub (f g : U → ℝ) :
    avg (fun u => f u - g u) = avg f - avg g := by simp [avg,Finset.sum_sub_distrib,sub_div]
omit [Nonempty U] in
theorem avg_mul (r : ℝ) (f : U → ℝ) :
    avg (fun u => r * f u) = r * avg f := by simp [avg,← Finset.mul_sum,mul_div_assoc]
omit [Nonempty U] in
theorem avg_sum (f : U → D → ℝ) :
    avg (fun u => ∑ d, f u d) = ∑ d, avg (fun u => f u d) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]
omit [Nonempty U] in
theorem avg_prod (f : U × D → ℝ) :
    avg f = avg (fun d => avg (fun u => f (u,d))) := by
  unfold avg cardR
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,Finset.sum_comm,←Finset.sum_div]
  ring
end Avg

abbrev Seed (K J : Type) := K × (J → K)
section Form
variable {K J : Type} [Field K] [Fintype K] [Fintype J] [DecidableEq J]

noncomputable def dot (r t : J → K) : K := ∑ j, r j * t j
noncomputable def lin (r : J → K) (u : Seed K J) : K := u.1 + dot r u.2

omit [Fintype K] [DecidableEq J] in
theorem dot_diff (r t u : J → K) : dot (r - t) u = dot r u - dot t u := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem dot_fiber {r : J → K} (hr : r ≠ 0) (b : K) :
    avg (fun t => ind (dot r t = b)) = 1 / cardR K := by
  obtain ⟨j,hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra! a
    exact hr (funext a)
  let bump (z : K) (k : J) := if k = j then z else 0
  let f (z : K) (u : J → K) := ind (dot r (u + bump z) = b)
  have hz (z : K) : avg (f z) = avg (fun t => ind (dot r t = b)) := by
    unfold avg
    rw [show ∑ u, f z u = ∑ u, ind (dot r u = b) from
      Equiv.sum_comp (Equiv.addRight (bump z)) (fun t => ind (dot r t = b))]
  have hu (u : J → K) : avg (fun z => f z u) = 1 / cardR K := by
    have e (z : K) : dot r (u+bump z) = dot r u + r j*z := by
      simp [dot,bump,mul_add,Finset.sum_add_distrib]
    have h (z : K) : dot r (u+bump z) = b ↔ z = (b-dot r u)/r j := by
      rw [e,eq_div_iff hj,mul_comm z]
      constructor <;> intro a <;> linear_combination a
    unfold avg
    simp [f,ind,h]
  calc
    _ = avg (fun z => avg (f z)) := by simp_rw [hz]; exact (avg_const _).symm
    _ = avg (fun u => avg (fun z => f z u)) := by
      unfold avg
      rw [←Finset.sum_div,←Finset.sum_div,Finset.sum_comm]
      ring
    _ = _ := by simp_rw [hu]; exact avg_const _

theorem leading (r : J → K) (b : K) (f : (J → K) → ℝ) :
    avg (fun u : Seed K J => ind (lin r u = b) * f u.2) =
      (1 / cardR K) * avg f := by
  rw [avg_prod,←avg_mul]
  apply congrArg avg
  funext u
  have e (a : K) : a + dot r u = b ↔ a = b - dot r u := by
    exact eq_sub_iff_add_eq.symm
  simp [avg,lin,e,ind,ite_mul,div_eq_mul_inv,mul_comm]

theorem first (r : J → K) (b : K) :
    avg (fun u : Seed K J => ind (lin r u = b)) = 1 / cardR K := by
  simpa only [mul_one,avg_const] using leading r b (fun _ => 1)

theorem pair (r t : J → K) (b c : K) (h : r ≠ t) :
    avg (fun u : Seed K J => ind (lin r u = b)*ind (lin t u = c)) = 1 / cardR K ^ 2 := by
  have e (u : Seed K J) : ind (lin r u = b)*ind (lin t u = c) =
      ind (lin r u = b)*ind (dot (r-t) u.2 = b-c) := by
    by_cases a : lin r u = b
    · have iff : lin t u = c ↔ dot (r-t) u.2 = b-c := by
        rw [dot_diff,←a,lin,lin]
        constructor <;> intro w <;> linear_combination -w
      rw [iff]
    · simp [ind,a]
  simp_rw [e]
  rw [leading r b (fun u => ind (dot (r-t) u = b-c)),dot_fiber (sub_ne_zero.mpr h)]
  ring

end Form
end
end FlowShop.Game
