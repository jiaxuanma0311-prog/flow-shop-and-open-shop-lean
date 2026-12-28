import RouteTraceBound

namespace SharpFlow.Indexed
variable {A K : Type} [Field K] [DecidableEq K] {n P : ℕ} (d : Indexed A K)

/-- A dense array for the ordinary matrix entries. Outside the valid
    rectangular range, preserve the extension of the semantic grid.
    Thus even algorithms defined on total functions see the same input. -/
def grid (valid : d.Valid n P) : Grid :=
  let a := d.prepare valid
  let entries := (a.emit.1.map List.toArray).toArray
  fun i j =>
    match entries[i]?.bind (fun r => r[j]?) with
    | some y => y
    | none => a.rendered i j

theorem grid_eq {a : Choices n P} (h : d.Describes a) (s : a.fullSpectrum) :
    d.grid h.valid = (a.routes s).matrix := by
  simp only [grid,h.agree,(a.emit_spec s).1,a.rendered_eq s]
  funext i j
  by_cases hi : i < a.count
  · by_cases hj : j < n
    · simp [List.getElem?_eq_getElem,hi,hj]
    · simp [List.getElem?_eq_getElem,hi,List.getElem?_eq_none,not_lt.mp hj]
  · simp [List.getElem?_eq_none,not_lt.mp hi]

open Advice.Eliminate
noncomputable def query (valid : d.Valid n P) (u k : ℕ) (alg : Algorithm) :=
  let m := (d.prepare valid).roster.length
  decide ((4*k*512^2)*⌊alg.time m n (d.grid valid)⌋₊ ≤ u*P^3*volume m n P)

end SharpFlow.Indexed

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

theorem grid_correct :
    let a := g.wired p legal inner outer f
    let h := g.wired_ok p legal inner outer f
    a.grid h.valid = (g.actual p legal inner outer f).matrix := by
  intro a h
  have cov : (g.selectedRows p legal inner outer f).fullSpectrum :=
    (table g.game (g.enc p legal) (g.system p legal).linearTest inner outer).spectrum
      (paths g.game (g.enc p legal) (g.system p legal).linearTest inner outer f)
  exact a.grid_eq h cov

theorem query_agrees (u d : ℕ) :
    let a := g.wired p legal inner outer f
    let h := g.wired_ok p legal inner outer f
    a.query h.valid u d = g.test p legal inner outer f u d := by
  intro a h
  have eg : a.grid h.valid = (g.selectedRows p legal inner outer f).rendered :=
    (g.grid_correct p legal inner outer f).trans (g.emitted p legal inner outer f).1.symm
  funext alg
  rw [Indexed.query,h.agree,Choices.roster_length,eg]
  rfl

end
end SharpFlow.Advice.Eliminate.Compact
#print axioms SharpFlow.Advice.Eliminate.Compact.query_agrees
