import OrbitPolyBank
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


theorem val_size (n : ℕ) : (ids n).list.length = n := by
  simp only [ids,list_seq,List.length_map,List.length_range]

omit [DecidableEq J] in
theorem first_gate [Nonempty E] :
    (entries o.edges (LiftPoly.edge o ei li ri)).fst.snd.snd.snd.fst =
      Gate.ident o.tape B.o := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have mem := o.edges.covers e
  unfold entries
  cases h : o.edges.items with
  | nil => rw [h] at mem; cases mem
  | cons => rfl

omit [DecidableEq J] in
theorem size_coords (ordered : Gate.Ordered o.tape) :
    (Gate.spine (ids o.tape.items.length) (Gate.ident o.tape B.o)).snd.list.length =
      o.coords.items.length := by
  have eq : ids o.tape.items.length = Gate.ids o.tape := (Gate.ids_eq o.tape).symm
  rw [eq,Gate.spine_eq _ _ ordered]
  simp only [MatrixWork.Order.coords,MatrixWork.optional,codeList,List.map_cons,List.map_map,
    seq,W.snd,list_seq,List.length_map]

theorem prepare_eq [Nonempty E] (ordered : Gate.Ordered o.tape) (bound : W)
    (small : (t+1)^o.pins.items.length ≤ bound.list.length)
    (marks : (t+1)^o.coords.items.length ≤ bound.list.length)
    (walks : (2^13)^t ≤ bound.list.length) :
    prepare (ids t) bound (entries o.seeds val) (LiftPoly.packet o ei li ri) =
      book o ei li ri := by
  have e : LiftPoly.packet o ei li ri = W.pair (ids o.tape.items.length)
      (.pair (ids o.pins.items.length) (entries o.edges (LiftPoly.edge o ei li ri))) := rfl
  have pin := seed_list o.pins (ids t) (ids o.pins.items.length) bound
    (val_size _) (val_size _) small
  have start := seed_list o.coords (ids t) _ bound (val_size _) (size_coords o ordered) marks
  simp only [prepare,e,show ∀ x y : W, (x.pair y).snd = y from fun _ _ => rfl,
    show ∀ x y : W, (x.pair y).fst = x from fun _ _ => rfl,first_gate,pin,start,val_size,
    word_ports _ walks,cross_entries]
  rfl

def ticket (q : Job G B (Start G B) (Fin N) MatrixWork.Port MatrixWork.Port) :=
  W.pair (LiftPoly.edge o ei li ri q.2.2.1.1.1.val) (.pair (Gate.seed o.pins q.2.1)
    (.pair (Gate.seed o.coords q.2.2.1.1.2)
      (.pair (.pair (internal o q.2.2.1.2.1) (turns q.2.2.1.2.2)) (turns q.2.2.2))))

theorem roster_eq :
    roster (book o ei li ri) =
      entries (MatrixWork.jobs G B o.edges o.pins o.coords o.seeds) (ticket o ei li ri) := by
  simp only [roster,book,bank,edges,messages,starts,inside,steps,
    show ∀ x y : W, (x.pair y).snd = y from fun _ _ => rfl,
    show ∀ x y : W, (x.pair y).fst = x from fun _ _ => rfl,cross_entries]
  simp only [entries,MatrixWork.jobs,Index.via,List.map_map]
  rfl

end SharpFlow.Advice.Eliminate.OrbitPoly
