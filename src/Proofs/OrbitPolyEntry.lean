import OrbitPolyTerminal
namespace SharpFlow.Advice.Eliminate.OrbitPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game FlowShop.Game.Projection Bundle.Apply.Work
open SharpFlow.RoutePoly UniformWork UniformWork.PortPoly
open SharpFlow.Tests (Start Job Family)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 8200
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {R : SharpFlow.Tests.Ports.Numbered.Provider}

open FlowShop.Game.Projection.Bundle.Apply
open SharpFlow.Tests.Ports.Numbered (Provider)
open Wiring Literature
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 9200

variable {p : Parameters} {a z i k L : ℕ} {F : Formula} {x v : Bits}
    [Fact (i+2).Prime] (H0 : SharpFlow.Tests.Ports.Numbered.Provider)

variable {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)
    {f : W → W} (step : GamePoly.Loop.UpdateExact H0 Q f ok)

theorem join (d : Closing.Codec.Data) :
    seq ((bits (GamePoly.Input.body d)).list ++ (bits d.w).list) =
      bits (GamePoly.Input.body d ++ d.w) := by
  simp only [bits,codeList,list_seq,List.map_append]

include step in
theorem assembled (b : Request p a z L) :
    assemble f a (overhead a p.A) z (b.prepared H0 Q ds ok hz) =
      GamePoly.Loop.frame (b.game H0 Q ds ok hz).source := by
  let x := bits (GamePoly.Input.body b.t)
  let P := ids ((clock x).list.length+1)
  have wp : P.list.length = (b.i+1)+1 := by
    have eq : b.i = Prime.row x.list.length := by
      rw [show x = bits (GamePoly.Input.body b.t) from rfl,bits_length]
      exact b.valid.eq
    simp only [P,clock,val_size,eq]
  change GamePoly.Loop.program f a (overhead a p.A) z (.pair P
    (seq ((bits (GamePoly.Input.body b.t)).list ++ (bits b.t.w).list))) = _
  rw [join]
  exact GamePoly.Loop.realize_ok H0 Q ok step b.t P wp ds hz
    b.valid.localSize b.valid.lower b.valid.upper

theorem entry_eq (r : Work.Build.Result H0 U F x v k (i+1) a z)
    (index : i = Prime.row (F.input x v k).length)
    (u : Wiring.Paths i) (input : W) (prime : i = Prime.row input.list.length)
    (sz : u.size = 2^PathWork.depth 26 (i+2))
    (yes : (Legal.program 36 (EndGame.wires r)).ok = true) :
    material H0 a (overhead a p.A) z input (GamePoly.Loop.frame r.source) =
      EndGame.entries r index u yes := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  let legal := Terminal.verified (p:=p) r.compact r.source.state r.source.masks index yes
  exact terminal (p:=p) H0 r.compact r.source legal u input prime sz

include step in
theorem exact_cells :
    CellData H0 Q ds ok hz L (program H0 f a (overhead a p.A) z) := by
  intro b u suc
  letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
  intro yes
  let input := (b.prepared H0 Q ds ok hz).fst.fst
  have prime : b.i = Prime.row input.list.length := by
    change b.i = Prime.row (bits b.raw).list.length
    rw [bits_length]
    exact b.valid.eq
  simp only [fetchPaths,SharpFlow.Tests.Ports.Numbered.Safe.run] at suc
  have sz := (SharpFlow.Tests.Ports.Numbered.Safe.sound suc).1
  exact (congrArg (material H0 a (overhead a p.A) z input) (assembled H0 Q ds ok hz step b)).trans
    (entry_eq H0 (b.game H0 Q ds ok hz) b.valid.eq u input prime sz yes)

include step in
theorem provision (ops : CheckOps m) (gen : Routine m H0) (hf : m.poly f) :
    ∃ cells, m.poly cells ∧ CellData H0 Q ds ok hz L cells :=
  ⟨_,program_poly ops gen hf _ _ _,exact_cells H0 Q ds ok hz step⟩

#print axioms exact_cells
#print axioms provision

end SharpFlow.Advice.Eliminate.OrbitPoly
