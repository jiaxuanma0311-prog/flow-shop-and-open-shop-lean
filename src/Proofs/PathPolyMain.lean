import PathPolyProgram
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
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {p : Parameters} {a z L : ℕ}
    {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

def cap (s : W) := s.fst.fst.fst
def advice (s : W) := s.fst.snd.snd.snd

def material (H : SharpFlow.Tests.Ports.Numbered.Provider) (s : W) : PathWork.Input :=
  ⟨readRows (advice s),graphs H (Prime.row (cap s).list.length+2)⟩

def execute (H : SharpFlow.Tests.Ports.Numbered.Provider) (s : W) :=
  run 26 (Prime.row (cap s).list.length+2) (material H s) s.snd

theorem execute_poly (h : CheckOps m)
    (ports : ∀ x : W → W, m.poly x → m.poly (fun s =>
      cube (graphs H (Prime.row (x s).list.length + 2)))) :
    m.poly (execute H) := by
  have left := m.left m.identity
  have hc : m.poly cap := m.left (m.left left)
  have ha : m.poly advice := m.right (m.right (m.right left))
  have hd : m.poly (fun s => encode (material H s)) :=
    m.pair (m.compose ha (normalize m)) (ports cap hc)
  exact run_poly h hc (m.right m.identity) hd 26

/-- No promise is made on the contents of the advice. The same program
runs on arbitrary words. For legal requests it computes the original
path even when the subsequent table check fails. -/
theorem exact_path (b : Request p a z L) (e j : ℕ) :
    execute H (.pair (b.prepared H Q ds ok hz) (seedParams (b.i+2) e j)) =
      nums (PathWork.produce (rawInput H b.i b.t.w) 26 (b.i+2) e j).xs := by
  have eq : Prime.row (bits b.raw).list.length = b.i := by
    rw [bits_length]
    exact b.valid.eq.symm
  simp only [execute,material,cap,advice,Request.prepared,Request.input,
    W.fst,W.snd,eq,read_rows]
  exact projects _ _ _ _

theorem program (h : CheckOps m)
    (ports : ∀ x : W → W, m.poly x → m.poly (fun s =>
      cube (graphs H (Prime.row (x s).list.length + 2)))) :
    ∃ walk, m.poly walk ∧ Traverses H Q ds ok hz L walk :=
  ⟨execute H,execute_poly h ports,fun b e _ j _ => exact_path Q ds ok hz b e j⟩

theorem table (h : CheckOps m)
    (ports : ∀ x : W → W, m.poly x → m.poly (fun s =>
      cube (graphs H (Prime.row (x s).list.length + 2)))) :
    ∃ g, m.poly g ∧ ∀ b : Request p a z L,
      g (b.prepared H Q ds ok hz) = b.table H := by
  obtain ⟨_,hw,point⟩ := program (L:=L) Q ds ok hz h ports
  exact all_paths H Q ds ok hz h hw point

#print axioms program
#print axioms table

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
