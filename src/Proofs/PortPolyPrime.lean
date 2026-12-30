import PortPolyAll
import UniformWorkSafeCore

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers SharpFlow.Tests.Ports.Numbered
variable {D : Class} {m : Native D} {H : Provider}

theorem for_prime (h : CheckOps m) (gen : Routine m H) (x : W → W) (hx : m.poly x) :
    m.poly (fun s => PathPoly.cube (PathPoly.graphs H (Prime.row (x s).list.length+2))) := by
  obtain ⟨u,hu,idx⟩ := SafeScan.row_count h hx
  have k := graphs_poly h gen hu hx idx
  simp only [idx] at k
  exact k

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
