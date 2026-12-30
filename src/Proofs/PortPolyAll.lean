import PortPolyTable
import PortPolyDim
import PathPolyBase

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers PathWork CheckWork SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {H : Provider} {u cap : W → W}

theorem one (h : CheckOps m) (gen : Routine m H)
    (hu : m.poly u) (hc : m.poly cap) (idx : ∀ s, (u s).list.length = Prime.row (cap s).list.length)
    {v : W → W} (hv : m.poly v) :
    m.poly (fun s => tab H (chosen (u s) (v s)) (2^13)) := by
  have vs := check_range h hc (vertices_poly h hu hv) (Small.par.pow (4*coeff 26))
    (fun s => vertices_bound _ _ _ (idx s))
  have t := tabulate gen vs (m.const (ids (2^12)))
    (n:=fun s => chosen (u s) (v s)) (q:=fun _ => 2^12)
    (fun _ => by simp) (fun _ => by simp [ids]) (fun _ => (by decide : 3 ≤ (2:ℕ)^12))
  exact t

private theorem map_fn {n : ℕ} {α β : Type} (f : Fin n → α) (g : α → β) :
    (List.ofFn f).map g = List.ofFn fun i => g (f i) := by
  exact List.ext_getElem (by simp) (fun _ _ _ => by simp only [List.getElem_map,List.getElem_ofFn])

theorem render (H : Provider) (P : ℕ) :
    PathPoly.cube (PathPoly.graphs H P) =
    seq (List.ofFn fun i : Fin (blocks 26 P) => tab H (graphSize 26 P i.val) (2^13)) := by
  simp only [PathPoly.cube,PathPoly.graphs,PathPoly.matrix,PathPoly.vector,PathPoly.nums,
    portsArray,build,List.toList_toArray,map_fn,entry]

private theorem match_row (H : Provider) (x : W) :
    (List.range (blocks 26 (x.list.length+2))).map (fun i => tab H (chosen x (.nat i)) (2^13)) =
    List.ofFn (fun i : Fin (blocks 26 (x.list.length+2)) =>
      tab H (graphSize 26 (x.list.length+2) i.val) (2^13)) := by
  refine List.ext_getElem (by rw [List.length_ofFn,List.length_map,List.length_range]) ?_
  intro i hi hj
  simp only [List.length_ofFn] at hj
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  simp only [chosen,W.num,clip,if_pos hj]

theorem graphs_poly (h : CheckOps m) (gen : Routine m H)
    (hu : m.poly u) (hc : m.poly cap) (idx : ∀ s, (u s).list.length = Prime.row (cap s).list.length) :
    m.poly (fun s => PathPoly.cube (PathPoly.graphs H ((u s).list.length+2))) := by
  have t := one h gen (m.compose (m.left m.identity) hu)
    (m.compose (m.left m.identity) hc) (fun s => idx s.fst) (m.right m.identity)
  have all := m.map (blocks_range h hu) t
  simp only [list_seq,List.map_map,Function.comp_def,W.fst,W.snd,match_row] at all
  simp only [render]
  exact all

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
