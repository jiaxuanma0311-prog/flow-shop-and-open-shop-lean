import GapGameApplyInvariant
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section

/-- Constants from Lemma 10.5 at exponent 1/32. The proof-size
    exponent may always be rounded up to an integer. -/
structure Parameters where
  α : ℝ
  γ : ℝ
  αp : 0 < α
  γp : 0 < γ
  A : ℕ
  first : ℕ

def Parameters.Fits (p : Parameters) (a : ℕ) :=
  225 ≤ a ∧ 1 ≤ (↑(30*a):ℝ) * p.α ∧ 24 ≤ (↑(30*a):ℝ) * p.γ

theorem Parameters.choose (p : Parameters) : ∃ a, p.Fits a := by
  obtain ⟨s,hs⟩ := exists_nat_ge (1 / p.α)
  obtain ⟨t,ht⟩ := exists_nat_ge (24 / p.γ)
  refine ⟨225+s+t,by omega,(div_le_iff₀ p.αp).mp (hs.trans ?_),
    (div_le_iff₀ p.γp).mp (ht.trans ?_)⟩
  · exact_mod_cast (by omega : s ≤ 30*(225+s+t))
  · exact_mod_cast (by omega : t ≤ 30*(225+s+t))

def length (T a : ℕ) := T^(30*a)
def exponent (a A : ℕ) := 30*a*A
def overhead (a A : ℕ) := 8*(9*a+exponent a A)

variable {p : Parameters} {T a u : ℕ} {M : Bundle}

theorem domain (ok : p.Fits a) (ht : 16 ≤ T) (start : p.first ≤ T)
    (P : Tight M T a) :
    p.first ≤ length T a ∧
    (length T a:ℝ)^(-p.α) ≤ 1/(T:ℝ) ∧ 1/(T:ℝ) ≤ 1/2 ∧
    (Fintype.card (M.S × Bool):ℝ) ≤ (length T a:ℝ)^p.γ ∧
    Fintype.card (M.S × Bool) ≤ T^24 := by
  have b : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have onto : Fintype.card (M.S × Bool) ≤ T^24 :=
    (P.alphabet (by omega)).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have pow (r : ℝ) : (length T a:ℝ)^r = (T:ℝ)^((↑(30*a):ℝ)*r) := by
    rw [Real.rpow_mul (by positivity),Real.rpow_natCast,length,Nat.cast_pow]
  refine ⟨start.trans (Nat.le_self_pow (by have := ok.1; omega) _),?_,?_,?_,onto⟩
  · rw [Real.rpow_neg (by positivity),one_div,pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le b ok.2.1)
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ T))
  · rw [pow]
    have h : (Fintype.card (M.S × Bool):ℝ) ≤ (T:ℝ)^24 := by exact_mod_cast onto
    exact h.trans ((Real.rpow_natCast _ 24).ge.trans
      (Real.rpow_le_rpow_of_exponent_le b (by simpa using ok.2.2)))

theorem shrink {m : ℕ} (ha : 225 ≤ a) (ht : 16 ≤ T)
    (small : m^32 ≤ length T a) : m ≤ T^(a-3) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 32 ≠ 0)).mp
  rw [←pow_mul]
  exact small.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem seeds {R : Type} [Fintype R] (P : Tight M (u^8) a)
    (h : Fintype.card R ≤ (length (u^8) a)^p.A) :
    Fintype.card (P.I × R) ≤ u^(overhead a p.A) := by
  rw [Fintype.card_prod,overhead,pow_mul,pow_add,exponent,pow_mul (u^8) (30*a)]
  exact Nat.mul_le_mul P.tape h

theorem enough {A : ℕ} (ha : 225 ≤ a) :
    25+8*a ≤ 6*overhead a A := by
  unfold overhead
  omega

theorem width {σ : Type} [Fintype σ] (ht : 16 ≤ T)
    (h : Fintype.card σ ≤ (length T a)^p.A) :
    Fintype.card σ ≤ T^(exponent a p.A + 1) := by
  rw [length,←pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

end
end FlowShop.Game.Projection.Bundle.Apply
