import RouteDimensions
import RouteLetterCost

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

/-- All row spaces are those seen at the actual outer-walk edges, with
    multiplicity. Rebuilding the pivot list at every inner position is
    allowed in this estimate. -/
def entry (j i r : ℕ) : ℕ :=
  let B := g.enc p legal
  let d := g.system p legal
  let job : Job g.game B (g.First p legal) Ω Z U := index g.game B j
  let e := edge g.game B outer job i
  Elimination.letter (Fintype.card g.Tape) (Fintype.card g.Readout)
    (t+1) i r d.coords (d.rows job.2.1 e)

theorem level_bound :
    t+1 ≤ g.billMachines p legal inner outer f := by
  let R := g.actual p legal inner outer f
  have low := R.variation_bounds.1.trans R.variation_bounds.2
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans low)

theorem entry_bound (j i r : ℕ) (hi : i < t+1) (hr : r < t+1) :
    g.entry p legal outer j i r ≤ 512*(g.billMachines p legal inner outer f)^7 := by
  let B := g.enc p legal
  let D := g.system p legal
  let job : Job g.game B (g.First p legal) Ω Z U := index g.game B j
  let e := edge g.game B outer job i
  obtain ⟨tape,readout,columns,_⟩ := input_dimensions g.game B Ω Z U
  have nm := (g.actual p legal inner outer f).n_le
  apply Elimination.letter_bound hi hr (g.level_bound p legal inner outer f)
  · have le := equations_size B.o (B.C (g.game.left e)) (B.idx e) job.2.1 (indices g.Tape)
    rw [indices_length] at le
    exact le
  · exact tape.trans nm
  · exact readout.trans nm
  · exact (indices_length _).le.trans (columns.trans nm)

def prep :=
  ∑ j ∈ Finset.range (g.jobs p legal Ω Z U),
    ∑ i ∈ Finset.range (t+1), ∑ r ∈ Finset.range (t+1), g.entry p legal outer j i r

theorem prep_bound : g.prep p legal outer ≤
    512*(g.billMachines p legal inner outer f)^10 := by
  let m := g.billMachines p legal inner outer f
  let n := g.jobs p legal Ω Z U
  have h : n ≤ m := (g.actual p legal inner outer f).n_le
  have h' : t+1 ≤ m := g.level_bound p legal inner outer f
  calc
    _ ≤ ∑ _j ∈ Finset.range n, ∑ _i ∈ Finset.range (t+1),
         ∑ _r ∈ Finset.range (t+1), 512*m^7 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro r hr
      exact g.entry_bound p legal inner outer f j i r (Finset.mem_range.mp hi)
        (Finset.mem_range.mp hr)
    _ = n*((t+1)*((t+1)*(512*m^7))) := by simp
    _ ≤ m*(m*(m*(512*m^7))) := Nat.mul_le_mul h
      (Nat.mul_le_mul h' (Nat.mul_le_mul_right _ h'))
    _ = 512*m^10 := by ring

end
end SharpFlow.Advice.Eliminate.Compact
