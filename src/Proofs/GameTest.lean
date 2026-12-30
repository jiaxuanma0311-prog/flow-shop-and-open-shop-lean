import GameLinear

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

/- A local Boolean circuit as its wiring relations. All gates can be imposed
   simultaneously, including constant gates used for acceptance and padding. -/
structure Circuit (I : Type) where
  bit : I → Prop
  band : I → I → I → Prop
  bnot : I → I → Prop
  copy : I → I → Prop
  one : I → Prop
  zero : I → Prop
  band_bits : ∀ i j k, band i j k → bit i ∧ bit j ∧ bit k

variable {K I J : Type} [Field K]
structure Checks (C : Circuit I) (X : I → K) (prod : I → I → K) : Prop where
  bit : ∀ i, C.bit i → prod i i = X i
  band : ∀ i j k, C.band i j k → X k = prod i j
  bnot : ∀ i j, C.bnot i j → X j = 1 - X i
  copy : ∀ i j, C.copy i j → X j = X i
  one : ∀ i, C.one i → X i = 1
  zero : ∀ i, C.zero i → X i = 0

def Valid (C : Circuit I) (o : I) (X : I → K) :=
  X o = 1 ∧ Checks C X (fun i j => X i * X j)

theorem boolean {C : Circuit I} {o : I} {X : I → K} (v : Valid C o X) (i : I) (h : C.bit i) :
    X i = 0 ∨ X i = 1 := by
  have a := v.2.bit i h
  change X i * X i = X i at a
  have b : X i * (X i - 1) = 0 := by rw [mul_sub,a,mul_one,sub_self]
  exact (mul_eq_zero.mp b).imp_right sub_eq_zero.mp

structure Vector (K I : Type) where
  H : I → I → K
  b : I → K

namespace Vector
variable (d : Vector K I) (C : Circuit I) (o : I)

structure Local : Prop where
  leading : d.H o o = 1
  symm : ∀ i j, d.H i j = d.H j i
  checks : Checks C (d.H o) d.H

/- This predicate concerns only columns read on every incident edge. -/
def Low : Prop := d.Local C o ∧ ∀ i, C.bit i → ∀ a, d.H a i = d.H a o * d.H o i

theorem decode (h : d.Low C o) : Valid C o (d.H o) := by
  have prods (i j) (hj : C.bit j) : d.H i j = d.H o i * d.H o j := by
    rw [h.2 j hj i,h.1.symm i o]
  have z := h.1.checks
  refine ⟨h.1.leading,?_,?_,z.bnot,z.copy,z.one,z.zero⟩
  · intro i hi
    exact (prods i i hi).symm.trans (z.bit i hi)
  · intro i j k a
    exact (z.band i j k a).trans (prods i j (C.band_bits i j k a).2.1)

variable [Fintype J] (idx : J → I)
def row (a : I) (j : J) : K := d.H a (idx j)
def Test (u : Seed K J) := d.Local C o ∧
  ∀ a, u.1 * d.H a o + dot (d.row idx a) u.2 = -d.b a

theorem lead_test {u : Seed K J} (h : d.Test C o idx u) :
    lin (d.row idx o) u = -d.b o := by
  have e := h.2 o
  rw [h.1.leading,mul_one] at e
  exact e

def residual (a : I) (j : J) := d.H a (idx j) - d.H a o * d.H o (idx j)

theorem second_test {u : Seed K J} (h : d.Test C o idx u) (a : I) :
    dot (d.residual o idx a) u.2 = -d.b a + d.H a o * d.b o := by
  have e : dot (d.residual o idx a) u.2 =
      dot (d.row idx a) u.2 - d.H a o * dot (d.row idx o) u.2 := by
    simp [dot,residual,row,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [e]
  have p := d.lead_test C o idx h
  unfold lin at p
  linear_combination h.2 a - d.H a o * p

variable [Fintype K] [DecidableEq J]
theorem high_bound (exposes : ∀ i, C.bit i → ∃ j, idx j = i)
    (high : ¬d.Low C o) :
    avg (fun u => ind (d.Test C o idx u)) ≤ 1 / cardR K ^ 2 := by
  by_cases good : d.Local C o
  · obtain ⟨i,hi,a,h⟩ : ∃ i, C.bit i ∧ ∃ a, d.H a i ≠ d.H a o * d.H o i := by
      by_contra! bad
      exact high ⟨good,bad⟩
    obtain ⟨j,hj⟩ := exposes i hi
    have nz : d.residual o idx a ≠ 0 := by
      intro eq
      have s := congrFun eq j
      simp [residual,hj] at s
      exact h (sub_eq_zero.mp s)
    let f (t : J → K) := ind (dot (d.residual o idx a) t = -d.b a + d.H a o*d.b o)
    have p (u : Seed K J) :
        ind (d.Test C o idx u) ≤ ind (lin (d.row idx o) u = -d.b o) * f u.2 := by
      by_cases k : d.Test C o idx u
      · simp [ind,k,d.lead_test C o idx k,f,d.second_test C o idx k a]
      · rw [show ind (d.Test C o idx u) = 0 by simp [ind,k]]
        exact mul_nonneg (ind_nn _) (ind_nn _)
    refine le_trans (avg_mono p) (le_of_eq ?_)
    rw [leading _ _ f]
    unfold f
    rw [dot_fiber nz]
    ring
  · have e (u : Seed K J) : ind (d.Test C o idx u) = 0 := by simp [Test,ind,good]
    simp_rw [e]
    rw [avg_const]
    exact one_div_nonneg.mpr (sq_nonneg _)

end Vector

end
end FlowShop.Game
