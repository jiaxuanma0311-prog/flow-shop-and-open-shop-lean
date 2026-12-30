import RouteSpectral

namespace SharpFlow.Tests
open FlowShop FlowShop.Game
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640
variable {E X Y H S I J Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
  (inner : Start G B × Ω → Z → Start G B × Ω)
  (outer : ∀ y, Base G B y × Paths (Start G B × Ω) Z t → U →
    Base G B y × Paths (Start G B × Ω) Z t)
  (f : Family (t+1) Ω)

omit [Nonempty E] [Fintype X] [Fintype S] [Nonempty S]
    [Nonempty Ω] [Nonempty Z] [Nonempty U] in
theorem count_bound {a b c : ℕ}
    (deg₁ : Fintype.card Z = 2^13) (deg₂ : Fintype.card U = 2^13)
    (edges : Fintype.card E ≤ 2^(a*(t+1)))
    (dim : (Nat.log 2 (t+1)+1) * (Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1))
      ≤ b*(t+1)) (seeds : Fintype.card Ω ≤ 2^(c*(t+1))) :
    Fintype.card (Job G B (Start G B) Ω Z U) ≤ 2^((a+b+c+26)*(t+1)) := by
  rw [jobs_standard,deg₁,deg₂,← pow_add,← pow_mul]
  have w : (t+1)^(Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1)) ≤ 2^(b*(t+1)) := by
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t+1)).le _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) dim
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul edges w) seeds)
    (le_refl (2^((13+13)*t)))).trans ?_
  simp only [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [Nat.add_mul]
  omega

omit [Fintype S] [Nonempty S] in
theorem parameter_scale {a b c : ℕ}
    (deg₁ : Fintype.card Z = 2^13) (deg₂ : Fintype.card U = 2^13)
    (edges : Fintype.card E ≤ 2^(a*(t+1)))
    (dim : (Nat.log 2 (t+1)+1) * (Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1))
      ≤ b*(t+1)) (seeds : Fintype.card Ω ≤ 2^(c*(t+1))) :
    let m := (selected G B (maps G B) inner outer f).count
    let n := Fintype.card (Job G B (Start G B) Ω Z U)
    let r := reduction G B (maps G B) inner outer f
    m ≤ 2^((a+b+c+30)*(t+1)) ∧
    height r.matrix m n = (t+1)+1 ∧
    2*(t+1) ≤ Nat.log 2 (variation r.matrix m n+2) ∧
    Nat.log 2 (variation r.matrix m n+2) ≤ (a+b+c+30)*(t+1)+1 ∧
    2*(t+1) ≤ Nat.log 2 m ∧ Nat.log 2 m ≤ (a+b+c+30)*(t+1) := by
  intro m n r
  have hn := count_bound G B deg₁ deg₂ edges dim seeds
  have hm : m ≤ 2^((a+b+c+30)*(t+1)) :=
    (selected G B (maps G B) inner outer f).machine_bound hn
  exact ⟨hm,r.parameter_bounds hm⟩

end
end SharpFlow.Tests

