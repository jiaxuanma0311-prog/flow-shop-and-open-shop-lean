import Transfer
import BinaryTree

/-! The closing implications of A.2 and A.3. All remaining inputs are
explicit. In particular there is no assumption that the divergence is
bounded, even on average, or that the target table bound holds. -/
namespace FlowShop.CurrentPaths
open Real Finset Reveal
open FlowShop.Entropy (h)
noncomputable section

variable {K X : Type} [Fintype K] [Fintype X]

/-- The averaged version, with the factor 3 in front of C. Here C
includes the paper's sqrt β, z is sqrt P, and A includes the coarse cost. -/
theorem divergence_bound (p : K → X → ℝ) (q q₀ : X → ℝ) (f c : K → Reveal X)
    (hp : ∀ k x, 0 ≤ p k x) (hq : ∀ x, 0 ≤ q x) (hq₀ : ∀ x, 0 < q₀ x)
    (ac : ∀ k x, 0 < p k x → 0 < q x)
    (p1 : ∀ k, ∑ x, p k x = 1) (q1 : ∑ x, q x = 1) (one : ∑ x, q₀ x = 1)
    {z A C : ℝ} (zp : 0 < z) (ratio : ∀ x, q x ≤ 13*z^2*q₀ x)
    (ff : ∀ k, full (f k)) (fc : ∀ k, full (c k)) (rf : ∀ k, Refines (f k) (c k))
    (ok : ∀ k, fair q₀ (f k)) (cp : 0 ≤ C) (small : 3*C ≤ 1/2)
    (cost : ∀ k, kl (p k) q ≤ A + C*G (f k) (c k) (p k))
    (overlap : z * (∑ k, G (f k) (c k) q) ≤ (Fintype.card K : ℝ)) :
    ∑ k, kl (p k) q ≤ (Fintype.card K : ℝ) * (2 * (A+C*(log 13+8))) := by
  have positive (k : K) : 0 ≤ kl (p k) q := by
    have t := logsum univ (p k) q (fun i _ => hp k i) (fun i _ => hq i) (fun i _ => ac k i)
    rw [p1 k,q1,show term 1 1 = 0 by simp [term,h]] at t
    exact t
  have pt (k : K) :
      kl (p k) q ≤ 2 * (A + C*(z*G (f k) (c k) q + log 13 + 7)) := by
    apply absorb (cost k) _ cp small (positive k)
    linarith [transfer (hp k) hq hq₀ (ac k) (p1 k) q1 one zp ratio
      (ff k) (fc k) (rf k) (ok k)]
  have m := sum_le_sum (s:=univ) (fun k _ => pt k)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at m
  linarith [mul_le_mul_of_nonneg_left overlap cp]

/-- Reduce the final table bound to read counts, a local entropy
inequality and a reference overlap estimate. The laws may have zeros
on unavailable entries, and the count experiment need not be finite. -/
theorem records_from_traversals {Ω : Type}
    (p : K → X → ℝ) (q q₀ : X → ℝ) (f c : K → Reveal X) (s : Finset X)
    (hp : ∀ k x, 0 ≤ p k x) (hq : ∀ x, 0 ≤ q x) (hq₀ : ∀ x, 0 < q₀ x)
    (ac : ∀ k x, 0 < p k x → 0 < q x)
    (p1 : ∀ k, ∑ x, p k x = 1) (q1 : ∑ x, q x = 1) (one : ∑ x, q₀ x = 1)
    {z A C : ℝ} (zp : 0 < z) (ratio : ∀ x, q x ≤ 13*z^2*q₀ x)
    (ff : ∀ k, full (f k)) (fc : ∀ k, full (c k)) (rf : ∀ k, Refines (f k) (c k))
    (ok : ∀ k, fair q₀ (f k)) (cp : 0 ≤ C) (small : 3*C ≤ 1/2)
    (cost : ∀ k, kl (p k) q ≤ A + C*G (f k) (c k) (p k))
    (overlap : z * (∑ k, G (f k) (c k) q) ≤ (Fintype.card K : ℝ))
    {B S ε : ℝ} (bp : 0 < B) (sp : 0 < S)
    (size : ∑ x ∈ s, q x = B/(B+S)) (kn : 0 < (Fintype.card K : ℝ))
    (w count lost finite : K → Ω → ℝ) (short done : K → Ω → Prop)
    [∀ k, DecidablePred (short k)] [∀ k, DecidablePred (done k)]
    (loss probShort probDone : K → ℝ)
    (nn : ∀ k i, 0 ≤ w k i) (nf : ∀ k i, 0 ≤ finite k i) (nl : ∀ k i, 0 ≤ lost k i)
    (large : ∀ k i, ¬short k i → S/4 ≤ count k i)
    (keep : ∀ k i, done k i → count k i - lost k i ≤ finite k i)
    (p₁ : ∀ k, HasSum (fun i => if done k i then w k i else 0) (probDone k))
    (p₂ : ∀ k, HasSum (fun i => if short k i then w k i else 0) (probShort k))
    (p₃ : ∀ k, HasSum (fun i => w k i * lost k i) (loss k))
    (p₄ : ∀ k, HasSum (fun i => w k i * finite k i) (S * ∑ x ∈ s, p k x))
    (good : ∀ k, 1/2-ε ≤ probDone k) (shortBound : ∀ k, probShort k ≤ 1/4)
    (lossBound : ∀ k, loss k + S*ε/4 ≤ S/80) :
    S * exp (-(20*(2 * (A+C*(log 13+8))+log 2))) ≤ B := by
  refine table_lower p q hp hq ac p1 q1 s bp sp ?_ size kn
    (divergence_bound p q q₀ f c hp hq hq₀ ac p1 q1 one zp ratio ff fc rf ok cp small cost overlap)
  intro k
  exact surviving (w k) (count k) (lost k) (finite k) (short k) (done k) sp
    (nn k) (nf k) (nl k) (large k) (keep k) (p₁ k) (p₂ k) (p₃ k) (p₄ k)
    (good k) (shortBound k) (lossBound k)

end
end FlowShop.CurrentPaths