import RouteReduction

namespace SharpFlow.Tests
open FlowShop FlowShop.Game Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640
variable {E X Y H S I J : Type} (T Ω Z U : Type) {t : ℕ}
  [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Fintype Y]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [Fintype Ω] [Fintype T] [Fintype Z] [Fintype U]

theorem jobs_count :
    Fintype.card (Job G B T Ω Z U) = Fintype.card E *
      (t+1)^(Fintype.card J+1) * (t+1)^(Fintype.card (Slot B.o)+1) *
      Fintype.card T * Fintype.card Ω * (Fintype.card Z)^t * (Fintype.card U)^t := by
  have fibers : ∑ y, Fintype.card (Incoming G y) = Fintype.card E := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.right)
  rw [←fibers]
  simp only [Job,Fintype.card_sigma,Seed,Start,Base,Paths,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem jobs_standard :
    Fintype.card (Job G B (Start G B) Ω Z U) = Fintype.card E *
      (t+1)^(Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1)) *
      Fintype.card Ω * (Fintype.card Z*Fintype.card U)^t := by
  rw [jobs_count]
  simp only [Start,Seed,Fintype.card_prod,Fintype.card_fun,ZMod.card,mul_pow]
  ring
end
end SharpFlow.Tests

