import EliminateAlgorithm
import RouteEliminatedGap
namespace SharpFlow.Advice.Eliminate.Compact
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 2800000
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

/-- Use the same finite enumeration for each all-coordinate pass.
    This is a mathematical numbering; it does not supply a codec for an
    arbitrary finite type. -/
def indices (I : Type) [Fintype I] : List I :=
  List.ofFn (Fintype.equivFin I).symm

theorem indices_full {I : Type} [Fintype I] (i : I) : i ∈ indices I := by
  rw [indices,List.mem_ofFn]
  exact (Fintype.equivFin I).symm.surjective i

theorem indices_length (I : Type) [Fintype I] : (indices I).length = Fintype.card I :=
  List.length_ofFn

def system : Rows g.game (g.enc p legal) :=
  circuitRows _ _ (indices g.Tape) indices_full (indices _) indices_full

abbrev selectedRows := selected g.game (g.enc p legal) (g.system p legal).linearTest
  inner outer f

abbrev actual := reduction g.game (g.enc p legal) (g.system p legal).linearTest
  inner outer f

abbrev billMachines := (g.selectedRows p legal inner outer f).count

/-- Output of the counted list algorithm rather than the abstract grid.
    Every entry is accounted for, including the unit operations. -/
theorem emitted :
    let data := g.selectedRows p legal inner outer f
    let matrix := (g.actual p legal inner outer f).matrix
    data.rendered = matrix ∧ data.emit.1 = (List.range data.count).map
      (fun i => (List.range (g.jobs p legal Ω Z U)).map (matrix i)) ∧
      2*data.emit.2 + data.count ≤ data.count^2 := by
  intro data matrix
  have s : data.fullSpectrum :=
    (table g.game (g.enc p legal) (g.system p legal).linearTest inner outer).spectrum
      (paths g.game (g.enc p legal) (g.system p legal).linearTest inner outer f)
  exact ⟨data.rendered_eq s, data.emit_spec s⟩

end
end SharpFlow.Advice.Eliminate.Compact
