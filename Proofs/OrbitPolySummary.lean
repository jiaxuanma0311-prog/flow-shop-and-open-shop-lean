import OrbitPolyWalk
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

variable {E X Y H S I J : Type} {t N : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J]
  {G : FlowShop.Game.Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  (o : MatrixWork.Order G B (Fin N)) (ei : E → W) (li : X → W) (ri : Y → W)

theorem map_levels (f : W → W) (g : ℕ → W)
    (step : ∀ j, j ≤ t → f (.nat j) = g j) :
    mapW (levels (book o ei li ri)) f = codeList g (List.range (t+1)) := by
  change mapW (ids ((ids t).list.length+1)) f = _
  rw [val_size]
  simp only [mapW,ids,codeList,list_seq,List.map_map,Function.comp_def]
  exact congrArg seq (List.map_congr_left fun j h => step j (Nat.le_of_lt_succ (List.mem_range.mp h)))

variable [DecidableEq X] [DecidableEq E] [DecidableEq Y]
    [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [NeZero N]
    (H0 : SharpFlow.Tests.Ports.Numbered.Provider) (u : SharpFlow.Tests.Family (t+1) (Fin N))

variable (he : Function.Injective ei) (hl : Function.Injective li)
    (hr : Function.Injective ri) (ordered : Gate.Ordered o.tape)

theorem probe_list (j i : ℕ) :
    mapW (levels (book o ei li ri))
      (probe H0 (book o ei li ri) (vertex o ei li ri ((o.build H0 u).job j).1
        ((o.build H0 u).node j i))) =
      codeList (Project.pen (o.build H0 u) j i) (List.range (t+1)) := by
  apply map_levels
  intro k hk
  rw [probe_ok o ei li ri H0 u _ _ k hk]
  let s := o.build H0 u
  change W.pair (Gate.seed o.coords (s.sample j i k).1) _ = _
  rw [seed_row]
  rfl

include he hl hr ordered

theorem section_ok (j i : ℕ) (hi : i ≤ t) :
    let s := o.build H0 u
    let b := book o ei li ri
    let q := ticket o ei li ri (s.job j)
    sectionOf H0 b q (visit H0 b q (.nat i)) = Project.sectionAt s j i := by
  intro s b q
  unfold b q
  rw [visit_ok o ei li ri H0 u he hr _ i hi]
  change W.pair (line (book o ei li ri) (LiftPoly.edge o ei li ri (s.edgeAt j i)))
    (.pair (Gate.seed o.coords (s.node j i).1.2)
      (.pair (LiftPoly.project (Project.unary t) (LiftPoly.edge o ei li ri (s.edgeAt j i))
        (Gate.seed o.pins (s.job j).2.1))
        (mapW (levels (book o ei li ri))
          (probe H0 (book o ei li ri) (vertex o ei li ri (s.job j).1 (s.node j i)))))) = _
  rw [line_ok o ei li ri hl,seed_row o.coords,LiftPoly.project_ok _ _ _ _ ordered,
    probe_list o ei li ri H0 u]
  rfl

theorem dossier_ok (j : ℕ) :
    dossier H0 (book o ei li ri) (ticket o ei li ri ((o.build H0 u).job j)) =
      Project.packetAt (o.build H0 u) j :=
  map_levels o ei li ri _ _ (section_ok o ei li ri H0 u he hl hr ordered j)

theorem summary_ok : run H0 (book o ei li ri) (.nat u.size) = Project.summary (o.build H0 u) := by
  let s := o.build H0 u
  have eq : (edges (book o ei li ri)).list.length = s.edges.items.length := by
    change (entries o.edges (LiftPoly.edge o ei li ri)).list.length = o.edges.items.length
    rw [entries,list_seq,List.length_map]
  have row := Project.pull_jobs s (fun x => dossier H0 (book o ei li ri) (ticket o ei li ri x))
  have items : roster (book o ei li ri) = entries s.items (ticket o ei li ri) :=
    roster_eq o ei li ri
  rw [run,eq,items]
  simp only [mapW,entries,list_seq,codeList,List.map_map,Function.comp_def]
  change W.pair (.nat s.edges.items.length) (.pair (.nat u.size)
    (seq (s.items.items.map (fun x => dossier H0 (book o ei li ri) (ticket o ei li ri x))))) = _
  rw [←row]
  simp only [s,dossier_ok o ei li ri H0 u he hl hr ordered]
  rfl

theorem cells_ok : cells H0 (book o ei li ri) (.nat u.size) = sourceCells (o.build H0 u) := by
  rw [cells,summary_ok o ei li ri H0 u he hl hr ordered,Project.rebuild_eq,Project.source_eq]

end SharpFlow.Advice.Eliminate.OrbitPoly
