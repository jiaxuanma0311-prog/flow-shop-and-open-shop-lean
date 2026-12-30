import Closing
namespace FinalT2.Path
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Reveal FlowShop.Entropy Finset Real
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K] [Nonempty K]

def boundEntropy (A C : ℝ) := 2 * (A + C/16 + (1/16)*(log 13+8))

/-- Transfer on the same observed pairs, with the manuscript coefficients.
The proof uses the earlier high/low decomposition, which is also valid
when some time-position pairs have mass zero. -/
theorem select_good (p : K → X → ℝ) (q q₀ : X → ℝ) (f c : K → Reveal X)
    (hp : ∀ k x, 0 ≤ p k x) (hq : ∀ x, 0 ≤ q x) (hq₀ : ∀ x, 0 < q₀ x)
    (ac : ∀ k x, 0 < p k x → 0 < q x)
    (p1 : ∀ k, ∑ x, p k x = 1) (q1 : ∑ x, q x = 1) (one : ∑ x, q₀ x = 1)
    {P A C : ℝ} (pp : 0 < P) (ratio : ∀ x, q x ≤ 12*P*q₀ x)
    (ff : ∀ k, full (f k)) (fc : ∀ k, full (c k)) (rf : ∀ k, Refines (f k) (c k))
    (ok : ∀ k, fair q₀ (f k))
    (W ζ : K → ℝ)
    (fine : ∀ k, kl (p k) q ≤ A + 4*(1/256)*(W k/ζ k))
    (info : ∀ k, W k/ζ k ≤ 4*charge (p k) (f k))
    (coarse : ∀ k, charge (p k) (c k) ≤ C)
    (overlap : √P * (∑ k, G (f k) (c k) q) ≤ (Fintype.card K : ℝ)) :
    ∃ k, kl (p k) q ≤ boundEntropy A C := by
  have r (x) : q x ≤ 13*√P^2*q₀ x := by
    rw [Real.sq_sqrt pp.le]
    exact (ratio x).trans (mul_le_mul_of_nonneg_right (by linarith) (hq₀ x).le)
  have cost (k) : kl (p k) q ≤ (A+C/16) + (1/16) * G (f k) (c k) (p k) := by
    unfold G
    linarith [fine k,info k,coarse k]
  have h := divergence_bound p q q₀ f c hp hq hq₀ ac p1 q1 one (sqrt_pos.mpr pp)
    r ff fc rf ok (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) cost overlap
  have u : ∑ k, kl (p k) q ≤ ∑ _k : K, boundEntropy A C := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact h
  obtain ⟨k,_,e⟩ := exists_le_of_sum_le univ_nonempty u
  exact ⟨k,e⟩

def denSlots (A C : ℝ) : ℕ := ⌈6*exp (boundEntropy A C)⌉₊

theorem denSlots_pos (A C : ℝ) : 0 < denSlots A C := by
  unfold denSlots
  exact Nat.ceil_pos.mpr (by positivity)

theorem projection_to_slots (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ac : ∀ x, 0 < p x → 0 < q x)
    (p1 : ∑ x, p x = 1) (q1 : ∑ x, q x = 1)
    {A C S : ℝ} {J s : ℕ} (s₀ : 0 < s) (j₀ : 0 < J) (cap : (s:ℝ)/6 ≤ S)
    (E : Finset X) (fullE : ∑ x ∈ E, p x = 1)
    (small : ∑ x ∈ E, q x ≤ E.card / ((J:ℝ)*S))
    (klBound : kl p q ≤ boundEntropy A C) :
    J*s ≤ denSlots A C * E.card := by
  have sp : 0 < S := lt_of_lt_of_le (by positivity) cap
  have some : ∃ x ∈ E, 0 < p x := by
    by_contra! h
    have v := sum_eq_zero (s:=E) (fun x hx => (h x hx).antisymm (hp x))
    linarith
  obtain ⟨x,hx,px⟩ := some
  have bp : 0 < ∑ x ∈ E, q x := sum_pos' (fun i _ => hq i) ⟨x,hx,ac x px⟩
  have d := (event_projection p q hp hq ac p1 q1 E fullE rfl).trans klBound
  simp only [sub_self,term_zero,add_zero,term,h,log_one,mul_zero,one_mul,zero_sub] at d
  have a : exp (-(boundEntropy A C)) ≤ ∑ x ∈ E, q x := by
    rw [←Real.le_log_iff_exp_le bp]
    linarith
  have b := (le_div_iff₀ (by positivity : 0 < (J:ℝ)*S)).mp (a.trans small)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at b
  have c : (J:ℝ)*s ≤ (denSlots A C:ℝ)*E.card := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Nat.le_ceil (6*exp (boundEntropy A C))) (Nat.cast_nonneg _))
    linarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  exact_mod_cast c

#print axioms select_good
#print axioms projection_to_slots

end
end FinalT2.Path

