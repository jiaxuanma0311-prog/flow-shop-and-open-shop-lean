import RouteArray
import RouteCompact

namespace SharpFlow.Advice.Eliminate.Compact
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 400000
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

/-- Indexing used for a materialized row. -/
def axis (I : Type) [Fintype I] : Elimination.Layout I where
  coords := indices I
  addr i := (Fintype.equivFin I i).val

theorem axis_ok (I : Type) [Fintype I] : (axis I).Correct := by
  intro i
  simp [axis,indices,List.getElem?_eq_getElem]

def wired := Tests.wired g.game (g.enc p legal) inner outer f (g.system p legal)
  (axis _).addr

theorem wired_ok :
    (g.wired p legal inner outer f).Describes (g.selectedRows p legal inner outer f) :=
  Tests.wired_ok g.game (g.enc p legal) inner outer f (g.system p legal)
    (axis _).addr (axis_ok _)

theorem wired_output :
    let a := g.wired p legal inner outer f
    let h := g.wired_ok p legal inner outer f
    let matrix := (g.actual p legal inner outer f).matrix
    let m := g.billMachines p legal inner outer f
    (a.matrix h.valid).1 = (List.range m).map
      (fun i => (List.range (g.jobs p legal Ω Z U)).map (matrix i)) ∧
      2*(a.matrix h.valid).2 + m ≤ m^2 := by
  intro a h matrix m
  rw [h.output]
  exact (g.emitted p legal inner outer f).2

end
end SharpFlow.Advice.Eliminate.Compact
#print axioms SharpFlow.Advice.Eliminate.Compact.wired_output
