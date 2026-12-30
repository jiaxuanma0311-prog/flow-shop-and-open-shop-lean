import T2.Direct
import T2.Results
import PathPolyRaw
import PortPolyPrime

namespace FinalT2.Lifting
open SharpFlow FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring Wiring.Threshold Wiring.Padding Closing
open FlowShop.Game.Projection.Bundle.Apply Literature
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open SharpFlow.RoutePoly
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option exponentiation.threshold 6000
set_option synthInstance.maxSize 10000
variable {D NP : Class} {M : Native D} {rules : Rules M}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {p : Parameters}
    {E : Work.Provider p} {Q : Work.Build.Tables E}
    {d : ℕ}

def width := seedFactor depth alphabet
def cutoff := max (240*depth) (Joint.Orders.threshold 26)

theorem write (std : Conventions rules NP) (ports : PortPoly.Routine M H)
    (fit : Fits 501 100 d) (fast : FastNP rules) :
    Direct.PathProgram M d cutoff width := by
  let ops := std.operations
  obtain ⟨t,pt,correct⟩ := find_table std.call ops std.meyer fast
  obtain ⟨f,pf,out⟩ := PathPoly.raw_table ops (PortPoly.for_prime ops ports)
  have buffer := M.compose (M.pair M.identity pt) pf
  have win := OrbitPoly.window_poly ops (OrbitPoly.clock_poly ops M.identity)
  refine ⟨_,M.pair (Cap.ids_poly ops) (M.pair win buffer),?_⟩
  intro x
  let i := Prime.row x.length
  change cutoff ≤ i+2 → _
  intro h
  have big : 240*depth ≤ i+2 := (max_le_iff.mp h).1
  have large : Joint.Orders.threshold 26 ≤ i+2 := (max_le_iff.mp h).2
  obtain ⟨z,good,hz⟩ := correct (bits x)
  rw [bits_length] at good
  have em := emitted H good big
  rw [←raw_eq_list] at em
  have sz := cardinal i
  unfold PathWork.ID at sz
  rw [Fintype.card_fin] at sz
  refine ⟨_,original H good big,rawListing H i z,?_,em,by apply Nat.pow_pos; decide,sz,
    (explicit_paths H good fit big large).2.1⟩
  change W.pair (Cap.ids (bits x)) (.pair (OrbitPoly.window (OrbitPoly.clock (bits x)))
    (f (.pair (bits x) (t (bits x))))) = _
  rw [hz,out,OrbitPoly.window,OrbitPoly.clock,Cap.ids,OrbitPoly.val_size,bits_length]
  rfl

theorem single (std : Conventions rules NP) (ports : PortPoly.Routine M H)
    (dec : GamePoly.Decode.Canonical M Q) (ds : DS14) (fit : Fits 501 100 d)
    (fast : FastNP rules) :
    ∃ b, Reduction M b d := by
  obtain ⟨a,ok⟩ := p.choose
  have pos : 0 < d := by have := fit.1; omega
  exact ⟨_, Direct.single std.operations std.measure ports dec ds ok (z:=1024*a) le_rfl pos
    (write std ports fit fast)⟩

#print axioms write
#print axioms single
end
end FinalT2.Lifting
