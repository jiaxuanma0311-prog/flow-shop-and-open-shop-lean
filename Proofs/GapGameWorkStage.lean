import GapGameWorkPorts
namespace FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered
variable {M : Bundle} {u a h : ℕ}

/-- The three vertex and edge orders persist across scales. -/
structure Order (M : Bundle) where
  E : Index M.E
  X : Index M.X
  Y : Index M.Y



/-- Composition has one incidence per old edge, seed and query occurrence. -/
structure Packet (r : M.Input u a h) where
  source : Order M
  R : Index r.R
  J : Index r.J
  Z : Index r.Z

namespace Packet
variable {r : M.Input u a h} (P : Packet r) (H : Provider)

variable [DecidableEq M.E] [DecidableEq M.Y] [DecidableEq r.R]
    [DecidableEq r.J] [DecidableEq r.Z]

abbrev rows := P.J.prod (P.source.E.prod P.R)

noncomputable def lowered (hu : 16 ≤ u) : M.Input u a h :=
  { r with step := Ports.moveAt H P.rows r.D.compose.right u
           perm := fun y => (Ports.correct H P.rows _ hu y).1
           gap := by
             intro y
             have g := (Ports.correct H P.rows r.D.compose.right hu y).2
             convert g using 2 <;> congr! }

def allEdges : Index (Rows.Edge r) :=
  (Index.fin (degreeOf u)).prod ((Index.field r.q).prod P.rows)

noncomputable def orderOf (hu : 16 ≤ u) : Order ((P.lowered H hu).next hu) :=
  { E := P.allEdges
    X := P.R.prod P.source.Y
    Y := P.rows.prod (Index.field r.q) }

noncomputable def check (hu : 16 ≤ u) (B : SmallCheck r) : SmallCheck (P.lowered H hu) where
  I := B.I
  C := B.C
  localCheck :=
    { net := B.localCheck.net, yes := B.localCheck.yes
      sym := B.localCheck.sym, digit := B.localCheck.digit
      common := B.localCheck.common
      sound := B.localCheck.sound, complete := B.localCheck.complete }
  tape := B.tape
  symbol := B.symbol

def store := Ports.build H P.rows P.Z r.D.compose.right u

/-- Raw edge records retain the source incidence. It determines both
    the left endpoint and the reserved local output wire. -/
abbrev Item (r : M.Input u a h) := r.J × M.E × r.R
abbrev Record (r : M.Input u a h) :=
  Item r × (r.R × M.Y) × (Item r × ZMod r.q)

def describe (T : Array (Array (Item r))) (e : Rows.Edge r) : Record r :=
  let w := (Ports.lookup P.rows P.Z r.D.compose.right u T e.2.2 e.1).getD e.2.2
  (w,(w.2.2,M.game.right w.2.1),(e.2.2,e.2.1))

def edges : Array (Record r) :=
  let T := (P.store H).1
  P.allEdges.load (P.describe T)

omit [DecidableEq M.Y] in
theorem exact_edges (hu : 16 ≤ u) (e : Rows.Edge r) :
    P.allEdges.read (P.edges H) e = some
      (Rows.src (r:=P.lowered H hu) e,
       ((P.lowered H hu).next hu).game.left e,
       ((P.lowered H hu).next hu).game.right e) := by
  rw [edges,Index.reads]
  simp only [describe,store,Ports.stored,Option.getD_some]
  rfl

end Packet
end FlowShop.Game.Projection.Bundle.Apply.Work

