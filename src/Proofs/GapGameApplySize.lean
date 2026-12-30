import GapGameApplyGates

namespace FlowShop.Game.Projection.Bundle.Apply
open Classical SharpFlow.Advice.Eliminate.Sampling.Build
noncomputable section
variable {M : Bundle} {T a : ℕ}

theorem absorb {k x y c : ℕ} (ht : 16 ≤ T) (h : c ≤ 256)
    (hx : x ≤ T^k) (hy : y ≤ T^k) :
    c*x ≤ T^(k+2) ∧ x+y ≤ T^(k+2) := by
  have big : 256 ≤ T^2 := Nat.pow_le_pow_left ht 2
  rw [pow_add,mul_comm (T^k)]
  constructor
  · exact Nat.mul_le_mul (h.trans big) hx
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (le_trans (by decide : 2 ≤ 256) big))
    omega

namespace Tight
variable (P : Tight M T a) (x : M.X) {K : Type} [Fintype K]
    (bits : M.S × Bool ↪ (K → Bool))

theorem size (ht : 16 ≤ T) (ha : 225 ≤ a) (hk : Fintype.card K ≤ T^10) :
    ∃ V : SharpFlow.Advice.Eliminate.Net (P.Terminal x K),
      V.size ≤ T^(28*a+40) ∧ ∀ w, V.run (P.load x bits w) = decide (P.checks x w) := by
  have u : 0 < T := by omega
  have one (k : ℕ) : 1 ≤ T^k := Nat.pow_pos u
  have small (k : ℕ) : 13*(T^k) + 6 ≤ T^(k+2) := by
    have big : 256 ≤ T^2 := Nat.pow_le_pow_left ht 2
    rw [pow_add]
    exact le_trans (by have := one k; omega) (Nat.mul_le_mul_left _ big)
  have big : Fintype.card (M.S × Bool) * (Fintype.card K * 13 + 6) ≤ T^22 := by
    rw [show 22 = 10+(10+2) by rfl,pow_add]
    exact Nat.mul_le_mul (P.alphabet (by omega)) ((show _ ≤ 13*T^10+6 by omega).trans (small _))
  have input : Ready (P.wires x bits) (P.load x bits) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  obtain ⟨V,hv,h⟩ := P.budget x bits big _ input
  refine ⟨V,hv.trans ?_,h⟩
  have bound₁ : Fintype.card P.J * (4*T^22+13)+5 ≤ T^35 := by
    have v : 4*T^22+13 ≤ T^(22+2) := by
      have := one 22
      have hs := small 22
      omega
    have v' := Nat.mul_le_mul P.pins v
    rw [←pow_add] at v'
    change _ ≤ T^33 at v'
    exact (show _ ≤ 13*T^33+6 by omega).trans (small 33)
  have bound₂ : 6*T^22+17 ≤ T^35 := by
    have b : 2 ≤ T^22 := le_trans (by omega : 2 ≤ T) (Nat.le_self_pow (by decide) _)
    have c := small 22
    exact le_trans (by omega) (Nat.pow_le_pow_right u (by decide : 22+2 ≤ 35))
  have deg := (P.coords x (by omega)).trans (Nat.pow_le_pow_right u (by omega : 18*a ≤ 28*a))
  have a₁ := Nat.mul_le_mul deg bound₁
  have a₂ := Nat.mul_le_mul (P.toCompact.records x ht (by omega)) bound₂
  rw [←pow_add] at a₁ a₂
  have h₀ := small (28*a+35)
  exact le_trans (by omega) (Nat.pow_le_pow_right u (by omega : 28*a+35+2 ≤ 28*a+40))

theorem terminals (ht : 16 ≤ T) (ha : 225 ≤ a) (hk : Fintype.card K ≤ T^10) :
    Fintype.card (P.Terminal x K) ≤ T^(28*a+40) := by
  unfold Terminal
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_prod]
  have bound := Nat.mul_le_mul (P.coords x (by omega)) hk
  rw [←pow_add] at bound
  have p : 0 < T := by omega
  have two : 2 ≤ T^(18*a+10) := le_trans (by omega : 2 ≤ T) (Nat.le_self_pow (by omega) _)
  exact (absorb ht (c:=1) (by decide) two bound).2.trans (Nat.pow_le_pow_right p (by omega))

end Tight
end
end FlowShop.Game.Projection.Bundle.Apply
