import SeedExistShort

namespace FlowShop.CurrentPaths.Seed.Existence
open Finset
noncomputable section
variable {R U : Type} [Fintype R] [Fintype U] [Nonempty R]

/-- The seed passed to a child may depend on the entire row. Uniformity
    is needed for each fixed row, not independence across calls. -/
theorem length_step {W d : ℕ} {S δ : ℝ} (dn : 0 ≤ δ)
    (mask : R → Fin W → ℝ) (freq cost : Fin W → ℝ)
    (child : Fin W → U → ℝ) (port : R → Fin W → U → U)
    (perm : ∀ r i, Function.Bijective (port r i))
    (active : ∀ r i, 0 ≤ mask r i)
    (costs : ∀ i, 0 ≤ cost i ∧ cost i ≤ S)
    (err : ∀ i, mean (fun r => mask r i) ≤ freq i + δ)
    (mass : ∑ i, freq i * cost i ≤ S)
    (induction : ∀ i, mean (child i) ≤ cost i * (1+W*δ)^d) :
    mean (fun r => mean (fun u => ∑ i, mask r i * child i (port r i u))) ≤
      S * (1+W*δ)^(d+1) := by
  have inv (r : R) (i : Fin W) :
      mean (fun u => child i (port r i u)) = mean (child i) :=
    uniform_port (fun u (_ : Unit) => port r i u) (fun _ => perm r i) () _
  have step (i : Fin W) :
      mean (fun r => mask r i * mean (child i)) ≤
        (freq i*cost i + δ*S)*(1+W*δ)^d := by
    have nonneg : 0 ≤ mean (fun r => mask r i) :=
      (mean_const (A:=R) 0).symm.le.trans (mean_mono fun r => active r i)
    simp_rw [mul_comm (mask _ i),mean_scale]
    rw [mul_comm (mean (child i))]
    have n : 0 ≤ cost i * (1+W*δ)^d :=
      mul_nonneg (costs i).1 (by positivity)
    refine (mul_le_mul_of_nonneg_left (induction i) nonneg).trans
      ((mul_le_mul_of_nonneg_right (err i) n).trans ?_)
    rw [←mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (costs i).2 dn)) (by positivity)
  simp_rw [mean_sum,mean_scale,inv]
  refine (sum_le_sum (s:=univ) (fun i _ => step i)).trans ?_
  rw [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
  have z := mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (1+W*δ)^d)
  linarith

theorem length_step_program {W d width : ℕ} {S δ : ℝ} (dn : 0 ≤ δ)
    {A Q : Type} [Fintype A] [Fintype Q]
    (table : R → ℕ → A) (g : good table W width δ)
    (test : Fin W → Program A Q) (start : Fin W → Q) (size : Fintype.card Q ≤ width)
    (cost : Fin W → ℝ) (child : Fin W → U → ℝ) (port : R → Fin W → U → U)
    (perm : ∀ r i, Function.Bijective (port r i))
    (costs : ∀ i, 0 ≤ cost i ∧ cost i ≤ S)
    (mass : ∑ i, fresh (test i) W (start i) * cost i ≤ S)
    (induction : ∀ i, mean (child i) ≤ cost i * (1+W*δ)^d) :
    mean (fun r => mean (fun u => ∑ i, onRow (test i) (table r) W (start i) *
      child i (port r i u))) ≤ S * (1+W*δ)^(d+1) :=
  length_step dn _ (fun i => fresh (test i) W (start i)) cost child port perm
    (fun r i => (row_bounds (test i) (table r) W (start i)).1) costs (fun i => g Q size (test i) (start i))
    mass induction

#print axioms length_step
#print axioms length_step_program
end
end FlowShop.CurrentPaths.Seed.Existence
