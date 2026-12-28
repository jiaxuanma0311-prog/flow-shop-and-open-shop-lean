import UniformWorkCheckDim
import PathWorkInput
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

/-- Every array is stored as a list in increasing zero-based order. -/
def nums (xs : List ℕ) := seq (xs.map W.nat)
def vector (v : Array ℕ) := nums v.toList
def matrix (a : Array (Array ℕ)) := seq (a.toList.map vector)
def cube (s : Array (Array (Array ℕ))) := seq (s.toList.map matrix)
def symbol (s : PathWork.Symbol) :=
  W.pair (.pair (.bit s.1.1) (.bit s.1.2)) (vector s.2)
def row (r : Array PathWork.Symbol) := seq (r.toList.map symbol)
def rows (s : Array (Array PathWork.Symbol)) := seq (s.toList.map row)
def encode (a : PathWork.Input) := W.pair (rows a.advice) (cube a.graphs)

/-- One table per layer, then one row per port in Fin (2^13), then
    one entry per current vertex. Each entry is the next vertex.
    No inverse table is required. -/
def graphs (H : SharpFlow.Tests.Ports.Numbered.Provider) (P : ℕ) :=
  PathWork.build (fun i : Fin (PathWork.blocks 26 P) =>
    PathWork.portsArray (PathWork.graphSize 26 P i.val)
      (SharpFlow.Tests.Ports.Numbered.read (d:=2^13)
        (SharpFlow.Tests.Ports.Numbered.compile H (PathWork.graphSize 26 P i.val) (2^13)).1))

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
