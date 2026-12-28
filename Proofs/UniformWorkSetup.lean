import UniformWorkFront
import UniformWorkScale
import UniformWorkRowsEntry
import UniformWorkSafeCore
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


namespace Request
variable (b : Request p a z L)

def game := Work.Build.realize H Q b.t.F b.t.x b.t.v b.t.k ds ok hz
  b.valid.localSize b.valid.lower b.valid.upper (t:=b.i+1)

def prepared : W :=
  let u := b.game H Q ds ok hz
  .pair b.input (.pair (.nat b.i) (.pair
    (.pair (.nat u.w) (.pair (.nat u.bills.length) (.nat u.top)))
    (encRows (toRows b.i b.t.w))))

theorem prepare_program (h : CheckOps m) :
    ∃ make, m.poly make ∧ ∀ b : Request p a z L,
      make b.input = b.prepared H Q ds ok hz := by
  obtain ⟨r,hr,idx⟩ := SafeScan.row_count h (m.left m.identity)
  obtain ⟨read,readP,readOK⟩ := rows_program h
  obtain ⟨dim,dimP,dimOK⟩ := scale_realized h z
  have q := m.left m.identity
  have advice := m.left (m.right m.identity)
  have matrix := m.compose (m.pair hr advice) readP
  have scales := m.compose (m.pair q hr) dimP
  refine ⟨_,m.pair m.identity (m.pair (m.len hr) (m.pair scales matrix)),?_⟩
  intro b
  have eq : (r b.input).list.length = b.i :=
    (idx _).trans (by rw [input,W.fst,bits_length];exact b.valid.eq.symm)
  have dims := dimOK H Q b.t.F b.t.x b.t.v b.t.k ds ok hz b.valid
    (bits b.raw) (r b.input) (bits_length b.raw) eq
  change W.pair b.input (.pair (.nat (r b.input).list.length)
    (.pair (dim (.pair (bits b.raw) (r b.input))) (read (.pair (r b.input) (bits b.t.w))))) = _
  rw [dims,readOK,eq]
  rfl

def table : W := encPaths (rawListing H b.i b.t.w)

def testInput : W := .pair (.nat b.i) (.pair (bits b.raw) (b.table H))

theorem test_spec : safeCheck (b.testInput H) = W.bit (fetchPaths H b.i b.t.w).1.isSome :=
  safeCheck_fetch H b.raw b.t.w b.valid.eq

end Request

end
end SharpFlow.Advice.Eliminate.UniformWork
