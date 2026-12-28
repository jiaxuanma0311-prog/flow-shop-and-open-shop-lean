import RouteCharge
namespace SharpFlow.Choices
open Finset
variable {n P : ℕ} (a : Choices n P)

/-- All levels already occur among the first ordinary letters. -/
theorem spectrum_le (spectrum : a.fullSpectrum) : P ≤ n := by
  have cover : range P ⊆ (range n).image (fun j => a.exp j 0 0) := by
    intro e he
    obtain ⟨j,hj,h⟩ := spectrum e (mem_range.mp he)
    exact mem_image.mpr ⟨j,mem_range.mpr hj,h⟩
  simpa using (card_le_card cover).trans card_image_le

/-- Even repeated multiplication, with no table of precomputed powers,
    needs at most one extra operation per matrix cell on average: each
    machine pays only for its own nonunit entry. -/
theorem owner_powers (spectrum : a.fullSpectrum) :
    (((a.orderCost a.roster).1).map a.power).sum ≤ a.emit.1.flatten.length := by
  have rows (xs : List Visit) : (xs.map a.power).sum ≤ xs.length*P := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have e : a.power v < P := a.exp_lt _ _ _
      omega
  have output : a.emit.1.flatten.length = a.count*n := by
    rw [(a.emit_spec spectrum).1,List.length_flatten]
    simp [List.map_map,Function.comp_def]
  have len : (a.orderCost a.roster).1.length = a.count := by
    rw [(a.orderCost_spec a.roster).1,List.length_insertionSort,a.roster_length]
  refine (rows _).trans ?_
  rw [output,len]
  exact Nat.mul_le_mul_left _ (a.spectrum_le spectrum)

/-- Two mixed-radix keys per comparison, each using six multiply-add
    steps. Comparisons and the powers for the nonunit entries are
    included in the sorting/output allowance. -/
theorem scalar_output (spectrum : a.fullSpectrum) :
    let comparisons := a.emit.2
    let entries := a.emit.1.flatten.length
    let powers := ((a.orderCost a.roster).1.map a.power).sum
    25*comparisons + powers + 4*entries + a.roster.length ≤
      64*(a.roster.length + comparisons + entries) := by
  intro comparisons entries powers
  have h : powers ≤ entries := a.owner_powers spectrum
  omega

end SharpFlow.Choices
#print axioms SharpFlow.Choices.scalar_output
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

theorem scalar_ledger {a : ℕ} (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (prime : t+1 = Prime.row (F.input x v k).length + 2) :
    let data := g.selectedRows p legal inner outer f
    let visits := (data.orderCost data.roster).1
    let powers := (visits.map data.power).sum
    g.prep p legal outer +
      (25*data.emit.2 + powers + 4*data.emit.1.flatten.length + data.roster.length) ≤
      ((F.input x v k).length+2)^(10 + 40*(exponent h z a+4)) := by
  intro data visits powers
  have h : data.fullSpectrum :=
    (table g.game (g.enc p legal) (g.system p legal).linearTest inner outer).spectrum
      (paths g.game (g.enc p legal) (g.system p legal).linearTest inner outer f)
  exact (Nat.add_le_add_left (data.scalar_output h) _).trans
    (g.charge_length p legal inner outer f seed iz ou prime)
end
end SharpFlow.Advice.Eliminate.Compact
#print axioms SharpFlow.Advice.Eliminate.Compact.scalar_ledger
