import JobShop.PCP

/-! Quantitative transfer to the size formulation of SH. The relation Det
    denotes uniform deterministic evaluation in the indicated time budget.
    The theorem exposes the implementation obligation explicitly. -/
namespace JS
open Asympt
noncomputable section
variable {m d : ℕ} {η ε : ℝ} {rot : Bool} {P : PCP}

abbrev Deterministic := (CNF → Bool) → (CNF → ℝ) → Prop

def SizeSH (Det : Deterministic) : Prop :=
  ∀ (f : CNF → Bool) (t : CNF → ℝ), Det f t →
    (∀ x, f x = true ↔ x.Sat) →
    ∀ τ : ℝ, 0 < τ → ∀ c : ℝ, 0 < c →
      ¬ (∀ x, 4 ≤ x.N → t x ≤ (2:ℝ)^(c * (x.N:ℝ)^(1-τ)))

def polynomialBudget (x : CNF) (s : Step m) (r : ℕ) : ℝ :=
  (x.N:ℝ)^r * (s.weight:ℝ)^r

def coefficient (P : PCP) (m d : ℕ) (η : ℝ) (r : ℕ) :=
  ((r:ℝ) / (1-tau d)) / Real.log 2 + rate P m d η r + 1

theorem poly_input (r : ℕ) {N α : ℝ} (hn : 4 ≤ N) (hα : 0 < α) :
    N^r ≤ (2:ℝ)^(((r:ℝ)/α / Real.log 2)*N^α) := by
  have hn0 : 0 < N := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hn0.le hα) (Nat.cast_nonneg r)).trans
  exact le_of_eq (by field_simp;ring)

theorem coefficient_pos (P : PCP) (m : ℕ) (hd : 0 < d) (η : ℝ) (r : ℕ) :
    0 < coefficient P m d η r := by
  have e : 0 < 1-tau d := by linarith [tau_small hd]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 0 ≤ rate P m d η r := mul_nonneg (Size.coeff_nonneg _ _ _ _ _ _ _)
    (capTwo_pos hd (by positivity) P.K P.c).le
  unfold coefficient
  positivity

theorem combined {s : Step m} {x : CNF} (h : Prepared P m d rot η x s)
    (hd : 0 < d) (hn : 4 ≤ x.N) (r : ℕ) :
    polynomialBudget x s r ≤ (2:ℝ)^(coefficient P m d η r * (x.N:ℝ)^(1-tau d)) := by
  have e : 0 < 1-tau d := by linarith [tau_small hd]
  apply (mul_le_mul (poly_input r (by exact_mod_cast hn : 4 ≤ (x.N:ℝ)) e)
    (h.size_bound hd hn r) (by positivity) (by positivity)).trans
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),←add_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by unfold coefficient;linarith) (by positivity)

theorem sh_contradiction {Det : Deterministic} (sh : SizeSH Det)
    (hd : 0 < d) {alg : Instance m → ℝ} (ha : Approx m rot ε alg)
    (he : ε < (m:ℝ)-1) (hs : suitable m η ε)
    (plan : CNF → Step m) (ok : ∀ x, Prepared P m d rot η x (plan x))
    (r : ℕ) (exec : Det (fun x => (plan x).run η alg) (fun x => polynomialBudget x (plan x) r)) :
    False :=
  sh _ _ exec (fun x => (ok x).correct ha he hs) (tau d) (tau_pos hd)
    _ (coefficient_pos P m hd η r) (fun x hn => combined (ok x) hd hn r)

end
end JS
