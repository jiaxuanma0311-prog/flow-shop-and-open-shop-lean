import OrbitPolyCode
import OrbitPolySetup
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

variable [DecidableEq E] [DecidableEq Y]
    (H0 : SharpFlow.Tests.Ports.Numbered.Provider) (u : SharpFlow.Tests.Family (t+1) (Fin N))

theorem visit_ok (he : Function.Injective ei) (hr : Function.Injective ri)
    (q : Job G B (Start G B) (Fin N) MatrixWork.Port MatrixWork.Port)
    (i : ℕ) (hi : i ≤ t) :
    visit H0 (book o ei li ri) (ticket o ei li ri q) (.nat i) =
      vertex o ei li ri q.1
        (MatrixWork.stepAt ((o.build H0 u).outer q.1) t q.2.2.1 q.2.2.2 i) := by
  letI := MatrixWork.eqFn (Y:=ZMod (t+1)) o.coords
  letI := MatrixWork.eqFn (Y:=MatrixWork.Port) (Index.fin t)
  change orbit H0 (outside (book o ei li ri) (ri (G.right q.2.2.1.1.1.val)))
    (vertex o ei li ri q.1 q.2.2.1) (turns q.2.2.2) (.nat i) = _
  rw [q.2.2.1.1.1.property,outside_eq _ _ _ _ hr,MatrixWork.Order.build,MatrixWork.memo_eq]
  have h := lookup H0 (o.outside q.1) (vertex o ei li ri q.1)
    (vertex_inj o ei li ri he q.1) q.2.2.1 q.2.2.2 i hi
  have len : (entries (o.outside q.1) (vertex o ei li ri q.1)).list.length =
      (o.outside q.1).items.length := by rw [entries,list_seq,List.length_map]
  rw [orbit,len]
  exact h

theorem probe_ok (y : Y) (v : MatrixWork.Node G B (Fin N) y)
    (i : ℕ) (hi : i ≤ t) :
    probe H0 (book o ei li ri) (vertex o ei li ri y v) (.nat i) =
      internal o (MatrixWork.stepAt (o.build H0 u).inner t v.2.1 v.2.2 i) := by
  letI := MatrixWork.eqFn (Y:=ZMod (t+1)) o.coords
  change orbit H0 (entries o.inside (internal o)) (internal o v.2.1) (turns v.2.2) (.nat i) = _
  have len : (entries o.inside (internal o)).list.length = o.inside.items.length := by
    rw [entries,list_seq,List.length_map]
  rw [orbit,len]
  exact lookup H0 o.inside (internal o) (internal_inj o) v.2.1 v.2.2 i hi

omit [DecidableEq E] [DecidableEq Y] in
theorem line_ok [DecidableEq X] (hl : Function.Injective li) (e : E) :
    line (book o ei li ri) (LiftPoly.edge o ei li ri e) =
      .nat ((o.edges.items.map G.left).idxOf (G.left e)) := by
  have a : mapW (edges (book o ei li ri)) side =
      seq ((o.edges.items.map G.left).map li) := by
    change mapW (entries o.edges (LiftPoly.edge o ei li ri)) side = _
    simp only [mapW,entries,codeList,list_seq,List.map_map]
    rfl
  rw [line,a,list_seq]
  exact congrArg W.nat (Project.idxOf_map li hl _ _)

end SharpFlow.Advice.Eliminate.OrbitPoly
