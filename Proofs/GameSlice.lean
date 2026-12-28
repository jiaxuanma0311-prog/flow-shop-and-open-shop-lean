import GameCode

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

namespace Slice
variable {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
abbrev Sample (K A : Type) := Seed K A

noncomputable def component (f : Seed K A → ℝ) (d : A → K) (b : K) :=
  avg (fun z => f (b - dot d z,z))

omit [Fintype K] [DecidableEq A] in
theorem dot_swap (a b : A → K) : dot a b = dot b a := by simp [dot,mul_comm]

theorem unif {r : A → K} (nr : r ≠ 0) (x : K) (f : K → ℝ) :
    avg (fun d => f (x+dot r d)) = avg f := by
  have e (d : A → K) : f (x+dot r d) = ∑ b, f (x+b)*ind (dot r d = b) := by
    simp [ind,mul_ite]
  simp_rw [e,avg_sum,avg_mul,dot_fiber nr]
  rw [←Finset.sum_mul,show ∑ i, f (x+i) = ∑ i, f i from Equiv.sum_comp (Equiv.addLeft x) f]
  unfold avg
  ring

theorem swap_avg {U V : Type} [Fintype U] [Fintype V] (f : U → V → ℝ) :
    (avg fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := avg_flip f

theorem sum_flip {U V : Type} [Fintype U] [Fintype V] (f : U → V → ℝ) :
    ∑ x, avg (f x) = avg (fun y => ∑ x, f x y) := (avg_sum _).symm

theorem reconstruct (f : Seed K A → ℝ) (zero : ∀ z, avg (fun b => f (b,z)) = 0)
    (t : Seed K A) :
    ∑ d, component f d (lin d t) = f t := by
  have each (z : A → K) : avg (fun d => f (lin d t - dot d z,z)) =
      if z=t.2 then f t else 0 := by
    by_cases h : z=t.2
    · subst z
      simp [lin,avg_const]
    · have nr : t.2-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have eq (d : A → K) : lin d t - dot d z = t.1 + dot (t.2-z) d := by
        rw [lin,dot_diff,dot_swap t.2,dot_swap z,add_sub_assoc]
      simp_rw [eq]
      rw [unif nr t.1 (fun b => f (b,z)),zero,if_neg h]
  have tot := congrArg (fun g : (A → K) → ℝ => ∑ z, g z) (funext each)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at tot
  unfold component avg at *
  rw [←Finset.sum_div,Finset.sum_comm]
  rw [←Finset.sum_div] at tot
  exact tot

omit [Fintype K] [Fintype A] [DecidableEq A] in
theorem translate {U : Type} [Fintype U] [AddGroup U] (x : U) (f : U → ℝ) :
    avg (fun b => f (b+x)) = avg f := by
  unfold avg
  exact congrArg (fun a : ℝ => a / cardR U) (Equiv.sum_comp (Equiv.addRight x) f)

theorem fiber (f : Seed K A → ℝ) (d : A → K) (g : K → ℝ) :
    avg (fun t => f t * g (lin d t)) = avg (fun b => component f d b * g b) := by
  rw [avg_prod]
  have point (z : A → K) : avg (fun b => f (b,z) * g (lin d (b,z))) =
      avg (fun b => f (b - dot d z,z)*g b) := by
    rw [← translate (dot d z) (fun b => f (b - dot d z,z)*g b)]
    simp [lin]
  simp_rw [point]
  rw [avg_flip (fun z b => f (b-dot d z,z)*g b)]
  simp_rw [avg_right]
  rfl

theorem parseval (f : Seed K A → ℝ) (zero : ∀ z, avg (fun b => f (b,z)) = 0) :
    avg (fun t => f t ^ 2) = ∑ d, avg (fun b => component f d b ^2) := by
  have h (t : Seed K A) : f t ^ 2 = ∑ d, f t * component f d (lin d t) := by
    rw [←Finset.mul_sum,reconstruct f zero,pow_two]
  simp_rw [h,avg_sum]
  apply Finset.sum_congr rfl
  intro d _
  simpa only [pow_two] using fiber f d (component f d)

end Slice

end
end FlowShop.Game
