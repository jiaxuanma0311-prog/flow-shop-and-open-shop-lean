import UniformWorkSetup
import UniformWorkPad
import UniformWorkSeed
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring
noncomputable section
set_option exponentiation.threshold 6000

variable {p : Parameters} {a z d L : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)


/-- Residual pointwise proof obligation. Input data contain the actual
advice rows, and all ten seed parameters are already computed. -/
def Traverses (L : Nat) (walk : W → W) :=
  ∀ b : Request p a z L, ∀ e, e < b.i+2 → ∀ j, j < 2^PathWork.seedSize 26 (b.i+2) →
    walk (.pair (b.prepared H Q ds ok hz) (seedParams (b.i+2) e j)) =
      seq ((PathWork.produce (rawInput H b.i b.t.w) 26 (b.i+2) e j).xs.map W.nat)

theorem all_paths (h : CheckOps m) {walk : W → W}
    (hw : m.poly walk) (point : Traverses H Q ds ok hz L walk) :
    ∃ g, m.poly g ∧ ∀ b : Request p a z L,
      g (b.prepared H Q ds ok hz) = b.table H := by
  obtain ⟨params,hp,okP⟩ := seed_program h
  have l := m.left m.identity
  have data := m.right (m.left l)
  have one := m.compose (m.pair data hp) hw
  obtain ⟨g,hg,tab⟩ := pad_program h one
  refine ⟨_,m.compose (m.pair (m.left l) m.identity) hg,?_⟩
  intro b
  let y := b.prepared H Q ds ok hz
  change g (.pair (bits b.raw) y) = b.table H
  have index : Prime.row (bits b.raw).list.length = b.i := by
    rw [bits_length]; exact b.valid.eq.symm
  have eq := tab (rawInput H b.i b.t.w) (bits b.raw) y
  dsimp only at eq
  rw [index] at eq
  refine eq ?_
  intro e he j hj
  have k := okP (bits b.raw) y e j
  dsimp only at k
  rw [index] at k
  rw [k]
  exact point b e he j hj

end
end SharpFlow.Advice.Eliminate.UniformWork
