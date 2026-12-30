import PathPolyRaw
import PortPolyPrime

namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring

variable {H : SharpFlow.Tests.Ports.Numbered.Provider} (h : CheckOps m)
    (gen : PortPoly.Routine m H)
include h gen

theorem generate :
    ∃ g, m.poly g ∧ ∀ (x : W) (w : Bits),
      g (.pair x (bits w)) = encPaths (rawListing H (Prime.row x.list.length) w) :=
  raw_table h (PortPoly.for_prime h gen)

theorem test :
    ∃ g, m.poly g ∧ ∀ (x w : Bits),
      g (.pair (bits x) (bits w)) =
        .bit (fetchPaths H (Prime.row x.length) w).1.isSome :=
  checked_table h (PortPoly.for_prime h gen)

theorem from_input {p : Parameters} {a z L : ℕ} :
    ∃ g, m.poly g ∧ ∀ b : Request p a z L, g b.input = b.table H :=
  input_table h (PortPoly.for_prime h gen)

variable {p : Parameters} {a z L : ℕ}
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

theorem traversal :
    ∃ walk, m.poly walk ∧ Traverses H Q ds ok hz L walk :=
  program Q ds ok hz h (PortPoly.for_prime h gen)

theorem from_prepared :
    ∃ g, m.poly g ∧ ∀ b : Request p a z L,
      g (b.prepared H Q ds ok hz) = b.table H :=
  table Q ds ok hz h (PortPoly.for_prime h gen)

#print axioms generate
#print axioms test
#print axioms from_input
#print axioms from_prepared

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
