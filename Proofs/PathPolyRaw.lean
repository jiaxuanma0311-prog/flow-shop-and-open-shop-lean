import PathPolyMain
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

variable {H : SharpFlow.Tests.Ports.Numbered.Provider}
  (h : CheckOps m)
  (ports : ∀ x : W → W, m.poly x → m.poly (fun s =>
      cube (graphs H (Prime.row (x s).list.length + 2))))
include h ports

/-- Raw interface with no promise on the advice length or values.
Only the length of x sets the parameter of the construction. -/
theorem raw_table :
    ∃ g, m.poly g ∧ ∀ (x : W) (w : Bits),
      g (.pair x (bits w)) = encPaths (rawListing H (Prime.row x.list.length) w) := by
  have l := m.left m.identity
  obtain ⟨r,hr,idx⟩ := SafeScan.row_count h l
  obtain ⟨read,hrd,read_eq⟩ := rows_program h
  have rowsP := m.compose (m.pair hr (m.right m.identity)) hrd
  have filler := m.const .nil
  have data := m.pair (m.pair l filler) (m.pair filler (m.pair filler rowsP))
  obtain ⟨params,hp,seed_eq⟩ := seed_program h
  have one := m.compose (m.pair (m.right (m.left l)) hp) (execute_poly h ports)
  obtain ⟨g,hg,tab⟩ := pad_program h one
  refine ⟨_,m.compose (m.pair l data) hg,?_⟩
  intro x w
  let y := W.pair (.pair x .nil) (.pair .nil (.pair .nil
    (read (.pair (r (.pair x (bits w))) (bits w)))))
  change g (.pair x y) = _
  refine tab (rawInput H (Prime.row x.list.length) w) x y ?_
  intro e _ j _
  change execute H (.pair y (params (.pair (.pair (.pair x y) (.nat e)) (.nat j)))) = _
  rw [seed_eq]
  have er : (r (.pair x (bits w))).list.length = Prime.row x.list.length := idx _
  simp only [execute,material,cap,advice,y,W.fst,W.snd,read_eq,er,read_rows]
  exact projects _ _ _ _

theorem input_table {p : Parameters} {a z L : ℕ} :
    ∃ g, m.poly g ∧ ∀ b : Request p a z L, g b.input = b.table H := by
  obtain ⟨g,hg,res⟩ := raw_table h ports
  refine ⟨_,m.compose (m.pair (m.left m.identity) (m.left (m.right m.identity))) hg,?_⟩
  intro b
  have t := res (bits b.raw) b.t.w
  rw [bits_length,←show b.i = Prime.row b.raw.length from b.valid.eq] at t
  exact t

theorem checked_table :
    ∃ g, m.poly g ∧ ∀ (x w : Bits),
      g (.pair (bits x) (bits w)) =
        .bit (fetchPaths H (Prime.row x.length) w).1.isSome := by
  obtain ⟨g,hg,res⟩ := raw_table h ports
  have l := m.left m.identity
  obtain ⟨r,hr,idx⟩ := SafeScan.row_count h l
  refine ⟨_,m.compose (m.pair (m.len hr) (m.pair l hg)) (safeCheck_poly h),?_⟩
  intro x w
  simp only [idx,res,W.fst,bits_length]
  exact safeCheck_fetch H x w rfl

#print axioms raw_table
#print axioms checked_table

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
