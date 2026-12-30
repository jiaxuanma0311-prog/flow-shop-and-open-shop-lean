import RouteCodes

namespace FinalT2.Fourier
open FlowShop FlowShop.Game FlowShop.Game.Slice SharpFlow SharpFlow.Tests Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 720000
section
variable {P M : ℕ} {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
  (g : Fin P → Fin M → Seed K A → ℝ)

def centered (j : Fin P) (w : Fin M) (t : Seed K A) :=
  g j w t - avg (fun b => g j w (b,t.2))

omit [Fintype A] [DecidableEq A] in
theorem zero (j w z) : avg (fun b => centered g j w (b,z)) = 0 := by
  simp only [centered,avg_sub,avg_const,sub_self]

def mu (d : A → K) := ∑ j, ∑ w, avg (fun b => component (centered g j w) d b ^2)

theorem mu_nonneg (d : A → K) : 0 ≤ mu g d := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro l _
  exact (avg_const (U:=K) 0).symm.le.trans (avg_mono (fun _ => sq_nonneg _))

theorem mu_le (unit : ∀ j w t, 0 ≤ g j w t ∧ g j w t ≤ 1) :
    ∑ d, mu g d ≤ (P:ℝ)*M := by
  have fit (j w) : avg (fun t => centered g j w t ^2) ≤ 1 := by
    refine (avg_mono ?_).trans (avg_const _).le
    intro t
    have a := (avg_const (U:=K) 0).symm.le.trans (avg_mono (fun b => (unit j w (b,t.2)).1))
    have b := (avg_mono (fun b => (unit j w (b,t.2)).2)).trans (avg_const _).le
    have h := unit j w t
    unfold centered
    nlinarith
  unfold mu
  rw [rotate]
  have f (j w) := (parseval _ (zero g j w)).symm.le.trans (fit j w)
  refine le_trans (sum_le_sum (fun j _ => sum_le_sum (fun w _ => f j w))) ?_
  simp

def energy (S : Submodule K (Row K A)) (t : Seed K A) :=
  ∑ j, ∑ w, (smooth (move S) (centered g j w) t)^2

theorem energy_eq (S : Submodule K (Row K A)) :
    avg (energy g S) = ∑ d, mu g d * ind (orthogonal d S) := by
  unfold energy mu
  simp_rw [avg_sum,Finset.sum_mul]
  rw [rotate (D:=A → K) (N:=Fin P) (H:=Fin M)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro w _
  exact eq6 _ _ (zero g j w)

theorem window_point (S : Submodule K (Row K A)) (t : Seed K A)
    (mean : ∀ j w z, avg (fun b => g j w (b,z)) ≤ 8/9)
    (pick : Fin P → Fin M) (δ : ℝ) (pos : 0 ≤ δ) :
    2*δ*(∑ j, smooth (move S) (g j (pick j)) t) ≤
      P*(2*δ*(8/9)+δ^2) + energy g S t := by
  have per (j : Fin P) :
      2*δ*smooth (move S) (g j (pick j)) t ≤ 2*δ*(8/9)+δ^2 +
        ∑ w, (smooth (move S) (centered g j w) t)^2 := by
    have lo : smooth (move S) (g j (pick j)) t - 8/9 ≤
        smooth (move S) (centered g j (pick j)) t := by
      unfold smooth centered
      rw [avg_sub]
      exact sub_le_sub le_rfl ((avg_mono (fun u : S =>
          mean j (pick j) (t + move S u).2)).trans (avg_const _).le)
    have le := single_le_sum (f:=fun w => (smooth (move S) (centered g j w) t)^2)
      (fun w _ => sq_nonneg _) (mem_univ (pick j))
    refine le_trans ?_ (add_le_add_left le (2*δ*(8/9)+δ^2))
    nlinarith only [mul_le_mul_of_nonneg_left lo pos,
      sq_nonneg (smooth (move S) (centered g j (pick j)) t - δ)]
  rw [mul_sum]
  refine (sum_le_sum (fun j _ => per j)).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,energy,mul_add,le_refl]
end

end
end FinalT2.Fourier
