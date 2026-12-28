import RouteTraceCharge
import RouteWired
import RouteCharge
import RouteCompactAnswer

namespace SharpFlow.Advice.Eliminate.Compact
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 450000
variable {F : Formula} {x v : Bits} {k t b h z : ℕ} [Fact (t+1).Prime]
variable (g : Compact F x v k t b h z)
variable (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ a, g.M.game.valid y a)
variable {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
    [DecidableEq (Fin (4*z) → g.M.Y)]
variable
    (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
    (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
    (f : Tests.Family (t+1) Ω)

/-- The cached traversal pays exactly the indexed-table charge used in
    the input-length bound. -/
theorem trace_charge :
    let d := g.wired p legal inner outer f
    let valid := g.wired_ok p legal inner outer f
    d.trace valid.valid (Fintype.card g.Tape) (Fintype.card g.Readout) =
      g.charge p legal inner outer f := by
  intro d h
  have ok : d.layout.Correct := axis_ok _
  rw [Indexed.trace_spec _ ok h]
  rfl

theorem indexed_bound {a : ℕ} (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (prime : t+1 = Prime.row (F.input x v k).length + 2) :
    let d := g.wired p legal inner outer f
    let valid := g.wired_ok p legal inner outer f
    d.trace valid.valid (Fintype.card g.Tape) (Fintype.card g.Readout) ≤
      ((F.input x v k).length+2)^(10 + 40*(exponent h z a+4)) := by
  intro d hw
  exact le_trans (g.trace_charge p legal inner outer f).le
    (g.charge_length p legal inner outer f seed iz ou prime)

end
end SharpFlow.Advice.Eliminate.Compact
#print axioms SharpFlow.Advice.Eliminate.Compact.indexed_bound
