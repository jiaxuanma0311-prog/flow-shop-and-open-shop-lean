import Adaptive

/-! Appendix A.3: coarse/fine control and the final projection.
Here x ranges over the whole rectangle, infinity included.
The support condition is a hard restriction on positive entries. -/
namespace FlowShop.CurrentPaths
open Real Finset Reveal
open FlowShop.Entropy (h)
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K]

/-- Relative entropy cannot increase after recording one event. -/
theorem event_projection (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ac : ∀ x, 0 < p x → 0 < q x)
    (p1 : ∑ x, p x = 1) (q1 : ∑ x, q x = 1) (s : Finset X)
    {a b : ℝ} (pa : ∑ x ∈ s, p x = a) (qb : ∑ x ∈ s, q x = b) :
    term a b + term (1-a) (1-b) ≤ kl p q := by
  classical
  have side (u : Finset X) := logsum u p q (fun i _ => hp i)
    (fun i _ => hq i) (fun i _ => ac i)
  have lhs := side s
  have rhs := side sᶜ
  rw [pa,qb] at lhs
  have pc := sum_add_sum_compl s p
  have qc := sum_add_sum_compl s q
  rw [pa,p1] at pc
  rw [qb,q1] at qc
  rw [show ∑ x ∈ sᶜ, p x = 1-a by linarith,show ∑ x ∈ sᶜ, q x = 1-b by linarith] at rhs
  exact (add_le_add lhs rhs).trans_eq (sum_add_sum_compl s (fun x => term (p x) (q x)))

theorem event_lower {a b : ℝ} (ha : 1/20 ≤ a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b < 1) :
    (1/20)*log (1/b) - log 2 ≤ term a b + term (1-a) (1-b) := by
  have g := fork_nn (x:=a) (y:=1-a) (by linarith) (by linarith)
  rw [fork,show a+(1-a) = 1 by ring,show h 1 = 0 by simp [h],one_mul] at g
  have u := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha')
    (Real.log_nonpos (by linarith : 0 ≤ 1-b) (by linarith))
  have v := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (Real.log_nonpos hb.le hb'.le)
  rw [one_div b,Real.log_inv]
  unfold term
  linarith

theorem absorb {D G A B C : ℝ} (eq11 : D ≤ A + C*G)
    (transfer : G ≤ 3*D+B) (coef : 0 ≤ C)
    (small : 3*C ≤ 1/2) (dn : 0 ≤ D) :
    D ≤ 2*(A+C*B) := by
  linarith [mul_le_mul_of_nonneg_left transfer coef,mul_le_mul_of_nonneg_right small dn]

/-- Explicit constant version of the last projection, using an average
rather than assuming a divergence bound for every k. -/
theorem table_lower (p : K → X → ℝ) (q : X → ℝ)
    (hp : ∀ k x, 0 ≤ p k x) (hq : ∀ x, 0 ≤ q x)
    (ac : ∀ k x, 0 < p k x → 0 < q x)
    (p1 : ∀ k, ∑ x, p k x = 1) (q1 : ∑ x, q x = 1) (s : Finset X)
    {B S L : ℝ} (bp : 0 < B) (sp : 0 < S)
    (finite_mass : ∀ k, 1/20 ≤ ∑ x ∈ s, p k x)
    (size : ∑ x ∈ s, q x = B/(B+S))
    (kn : 0 < (Fintype.card K : ℝ))
    (bound : ∑ k, kl (p k) q ≤ (Fintype.card K : ℝ)*L) :
    S * exp (-(20*(L+log 2))) ≤ B := by
  have pt (k : K) : (1/20)*log ((B+S)/B)-log 2 ≤ kl (p k) q := by
    have sumle : ∑ x ∈ s, p k x ≤ 1 := (sum_le_sum_of_subset_of_nonneg
      (subset_univ s) (fun x _ _ => hp k x)).trans_eq (p1 k)
    have frac : B/(B+S) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have lo := event_lower (finite_mass k) sumle (by positivity) frac
    rw [one_div (B/(B+S)),inv_div] at lo
    exact lo.trans (event_projection (p k) q (hp k) hq (ac k) (p1 k) q1 s rfl size)
  have h := (sum_le_sum (s:=univ) (fun k _ => pt k)).trans bound
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have h' := le_of_mul_le_mul_left h kn
  have val : log ((B+S)/B) ≤ 20*(L+log 2) := by linarith
  have am := Real.exp_le_exp.mpr val
  rw [Real.exp_log (by positivity : 0 < (B+S)/B)] at am
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith [(div_le_iff₀ bp).mp am]
