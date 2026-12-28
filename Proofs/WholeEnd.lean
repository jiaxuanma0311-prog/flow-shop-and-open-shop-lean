import WholeSchedule
import WholeOps
import Mathlib.Data.Nat.Log

/-! All bounds refer to one cascade, one set of colors and one
    resulting schedule, chosen before comparison with any other schedule. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


open FlowShop FlowShop.Compose

theorem dyadic (a e : ℕ) : Compression.exponent a 1 ≤ e ↔ a ≤ 2^e := by
  constructor
  · intro h
    have le := rounded (x:=a) (u:=1) (by decide)
    rw [mul_one] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) h)
  · intro h
    exact Compression.minimal (by simpa using h : a ≤ 2^e*1)

theorem clog_eq (a : ℕ) : Compression.exponent a 1 = Nat.clog 2 a := by
  apply le_antisymm
  · rw [dyadic]
    exact Nat.le_pow_clog (by decide) _
  · rw [← Nat.le_pow_iff_clog_le (by decide)]
    exact (dyadic _ _).mp le_rfl

theorem common (s : Shop) (li : Signing) :
    ∃ (f : Signs s) (c : Colors ((build s).clk f 0)),
      (∀ L, 0 < L → L ≤ (build s).H → (build s).Good f L) ∧
      Schedule s.p (restore s.p (put c)) s.m s.n
        (∑ q ∈ frames ((build s).clk f 0), cost s q) ∧
      (∑ q ∈ frames ((build s).clk f 0), cost s q) ≤
        min (heights s).card (1+Nat.clog 2 (r s+1)) * (120*coeffBound) * B s ∧
      ∀ (calls : Round s → ℕ) (ω M U : ℝ) (other : ℕ),
        0 < s.n → 2 < ω → ω < 593/250 → 0 ≤ M → 0 ≤ U →
        (∀ i, (calls i:ℝ) ≤ M*((rows s f i:ℝ)*cols s i +
          (cols s i:ℝ)^(ω+2)*Real.log (2*(cols s i:ℝ))^3)) →
        (other:ℝ) ≤ U*((s.n*s.m:ℕ):ℝ)^3 →
        ((other + ∑ i, calls i : ℕ):ℝ) ≤
          (U + M*(1*20 + OperationCount.factor ω * (20:ℝ)^OperationCount.exponent)) *
            ((s.n*s.m:ℕ):ℝ)^OperationCount.exponent := by
  obtain ⟨f,h,g⟩ := sparse_batches s li
  refine ⟨f,goodColors h,g,schedule h _,?_,
    fun calls _ _ _ _ => actual_operations f calls⟩
  rw [← clog_eq]
  exact makespan h


end
end FlowShop.Whole

