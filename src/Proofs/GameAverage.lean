import GameSlice

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

namespace Slice
variable {K A U : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
  [Fintype U] [Nonempty U]

noncomputable def smooth (v : U → Seed K A) (f : Seed K A → ℝ) (t : Seed K A) :=
  avg (fun u => f (t+v u))

omit [Nonempty U] [Fintype A] [DecidableEq A] in
theorem smooth_zero (v : U → Seed K A) (f : Seed K A → ℝ)
    (zero : ∀ z, avg (fun b => f (b,z)) = 0) (z : A → K) :
    avg (fun b => smooth v f (b,z)) = 0 := by
  unfold smooth
  rw [avg_flip (fun b u => f ((b,z)+v u))]
  have h (u : U) : avg (fun b => f ((b,z)+v u)) = 0 :=
    (translate (v u).1 (fun b => f (b,z+(v u).2))).trans (zero _)
  simp_rw [h]
  simp [avg]

omit [Nonempty U] in
theorem smooth_component (v : U → Seed K A) (f : Seed K A → ℝ)
    (d : A → K) (b : K) :
    component (smooth v f) d b = avg (fun u => component f d (b+lin d (v u))) := by
  unfold component smooth
  rw [avg_flip (fun z u => f ((b-dot d z,z)+v u))]
  apply congrArg avg
  funext u
  rw [←translate (v u).2 (fun z => f (b+lin d (v u) - dot d z,z))]
  apply congrArg avg
  funext z
  have a : b+lin d (v u) - dot d (z+(v u).2) = b-dot d z+(v u).1 := by
    simp only [lin,dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  rw [a]
  rfl

theorem mean_component (f : Seed K A → ℝ) (zero : ∀ z, avg (fun b => f (b,z)) = 0)
    (d : A → K) : avg (component f d) = 0 := by
  unfold component
  rw [avg_flip (fun b z => f (b-dot d z,z))]
  have h (z : A → K) : avg (fun b => f (b-dot d z,z)) = 0 := by
    simp_rw [sub_eq_add_neg]
    exact (translate (-dot d z) (fun b => f (b,z))).trans (zero z)
  simp_rw [h,avg_const]

theorem smooth_kill (v : U → Seed K A) (f : Seed K A → ℝ)
    (zero : ∀ z, avg (fun b => f (b,z)) = 0)
    (d : A → K) (shift : ∀ a : K, ∃ p : Equiv.Perm U, ∀ u, lin d (v (p u)) = lin d (v u)+a)
    (b : K) : component (smooth v f) d b = 0 := by
  rw [smooth_component]
  let g (u : U) (a : K) := component f d (b+lin d (v u)+a)
  have hu (u : U) : avg (g u) = 0 := by
    unfold g
    simp_rw [add_comm (b+lin d (v u))]
    exact (translate _ (component f d)).trans (mean_component f zero d)
  have ha (a : K) : avg (fun u => g u a) = avg (fun u => component f d (b+lin d (v u))) := by
    obtain ⟨p,hp⟩ := shift a
    unfold avg
    apply congrArg (fun x : ℝ => x / cardR U)
    apply Fintype.sum_equiv p
    intro u
    rw [hp,←add_assoc]
  have t := avg_flip g
  simp_rw [hu,ha,avg_const] at t
  exact t.symm

variable (W' : Submodule K (Row K A))
noncomputable def move (w : W') : Seed K A := (w.val none,fun i => w.val (some i))

omit [Fintype K] [DecidableEq A] in
theorem move_eq (d : A → K) (w : W') : lin d (move W' w) = eval d w.val := by
  simp [lin,move,dot,eval,column,mul_comm]

theorem eq6 (f : Seed K A → ℝ) (zero : ∀ z, avg (fun b => f (b,z)) = 0) :
    avg (fun t => smooth (move W') f t ^2) =
      ∑ d, avg (fun b => component f d b ^2) * ind (orthogonal d W') := by
  rw [parseval _ (smooth_zero _ _ zero)]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : orthogonal d W'
  · have a (w : W') : lin d (move W' w) = 0 := (move_eq W' d w).trans (h _ w.property)
    simp_rw [smooth_component,a,add_zero,avg_const]
    simp [ind,h]
  · have tr (a : K) : ∃ p : Equiv.Perm W', ∀ w, lin d (move W' (p w)) = lin d (move W' w)+a := by
      unfold orthogonal at h
      push_neg at h
      obtain ⟨r,hr,nz⟩ := h
      refine ⟨Equiv.addRight ((a/eval d r) • (⟨r,hr⟩ : W')),?_⟩
      intro w
      rw [move_eq,move_eq]
      change eval d (w.val + (a/eval d r) • r) = _
      rw [eval_add,eval_smul,div_mul_cancel₀ _ nz]
    simp_rw [smooth_kill _ _ zero d tr]
    simp [ind,h,avg_const]

#print axioms eq6
end Slice

end
end FlowShop.Game
