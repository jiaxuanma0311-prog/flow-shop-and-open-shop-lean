import SeedExistCertificate
import JointScan

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {P W m : ℕ}

theorem grid_error (p : 2 ≤ P) :
    (((2*P^110:ℕ):ℝ)+1) * (1/(P:ℝ)^300) + 1/((2*P^110:ℕ):ℝ) ≤ 1/(P:ℝ)^110 := by
  have hp : 0 < P := by omega
  have pos : 0 < (P:ℝ) := by positivity
  have a : 1 ≤ (P:ℝ)^110 := by exact_mod_cast Nat.one_le_pow 110 P hp
  have b : 6 * ((P:ℝ)^110)^2 ≤ (P:ℝ)^300 := by
    have six : 6 ≤ P^80 := calc
      6 ≤ 2^3 := by decide
      _ ≤ P^3 := Nat.pow_le_pow_left p _
      _ ≤ P^80 := Nat.pow_le_pow_right hp (by decide)
    rw [← pow_mul,show 300 = 80 + 110*2 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast six) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h : (2*(P:ℝ)^110+1) * (1/(P:ℝ)^300) ≤ 1/(2*(P:ℝ)^110) := by
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (P:ℝ)^110)]
  exact (add_le_add h le_rfl).trans (le_of_eq (by field_simp; ring))

set_option exponentiation.threshold 1100 in
theorem control_size (p : 2 ≤ P) (c : m ≤ P^4) : m * (P^110+1) ≤ P^500 := by
  have hp : 0 < P := by omega
  have h : P^110 + 1 ≤ 2*P^110 := by have := Nat.one_le_pow 110 P hp; omega
  calc
    _ ≤ P^4 * (2*P^110) := Nat.mul_le_mul c h
    _ ≤ P^4 * (P*P^110) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)
    _ = P^115 := by ring
    _ ≤ P^500 := Nat.pow_le_pow_right hp (by decide)

theorem scan_error (p : 2 ≤ P) (ww : W < 2*P) :
    (W:ℝ)*(1/(P:ℝ)^110) + W*(1/((P^110:ℕ):ℝ)) + 1/(P:ℝ)^110 ≤ 1/(P:ℝ)^100 := by
  have hp : 0 < P := by omega
  have h : 2*W + 1 ≤ P^10 := calc
    _ ≤ 4*P := by omega
    _ ≤ P^9*P := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left p 2).trans
      (Nat.pow_le_pow_right hp (by decide : 2 ≤ 9)))
    _ = P^10 := by ring
  have q : (2*(W:ℝ)+1) * (P:ℝ)^100 ≤ (P:ℝ)^110 := by
    rw [show 110 = 10 + 100 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  rw [Nat.cast_pow,←mul_div_assoc,mul_one,←add_div,←add_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith


end Existence
end
end FlowShop.CurrentPaths.Seed

namespace FlowShop.CurrentPaths.Joint.ScanLaw
open Finset Kernel Seed Seed.Existence
noncomputable section

/-- One table works for arbitrary seed spaces, including adaptive block
    programs that depend on its entries. No advice-quality premise remains. -/
theorem join_from_samples {P e W : ℕ}
    {A V : Type} [Fintype A] [Fintype V] [Nonempty A] [Nonempty V]
    (hp : 2 ≤ P) (aw : Fintype.card (A × V) ≤ P^e) (ww : W < 2*P) :
    ∃ rows : Rows P e → Fin W → A × V, ∀
    (C U X : Type) [Fintype U] [Nonempty U] [Fintype C]
    (T : ℕ) (b : Block A C U (T+2)) (port : U → V → U)
    (c : Config) (l s : ℝ) (step : X → Clock T → Clock T)
    (L : Tree c X l) (D : Tree c X s) (p q : K T)
    (h : (1+2*c.β)*l = s) (_ : Implements step L p) (_ : Implements step D q)
    (_ : ∀ n x a u t, t ≤ b.clock n x a u t) (x : C)
    (_ : mixes port (1/(P:ℝ)^300)) (_ : Fintype.card C ≤ P^4)
    (_ : 1/(P:ℝ)^100 ≤ c.η)
    (_ : ∀ cut t, t < cut → value (target b cut) id W x t =
      (Kernel.split c p q t).E (bit cut.val)),
    Implements step (.node h true L D)
      (generated b port (fun i => extend (rows i)) W x) := by
  obtain ⟨rows,advice,_⟩ := paper_table hp aw ww
  refine ⟨rows,?_⟩
  intro C U X _ _ _ T b port c l s step L D p q h left right ad x mix size eta scan
  exact join b port _ h left right ad W x mix (by positivity) (grid_error hp)
    (by positivity) (control_size hp size) advice ((scan_error hp ww).trans eta) scan

#print axioms join_from_samples
end
end FlowShop.CurrentPaths.Joint.ScanLaw
