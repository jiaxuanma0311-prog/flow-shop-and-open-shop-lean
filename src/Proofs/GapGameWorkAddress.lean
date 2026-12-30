import GapGameWorkStage
namespace FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered
variable {M : Bundle} {u a h t : ℕ}

def Order.address [DecidableEq M.E] [DecidableEq M.Y] (o : Order M)
    (small : M.game.LocalSizes t a) : Addresses M (t^24) :=
  let R (y : M.Y) := o.E.fibre M.game.right y
  let code (e : M.E) := ((R (M.game.right e)).rank (⟨e,rfl⟩)).val
  { code := fun e => ⟨code e, by
      have k : (R (M.game.right e)).items.length ≤ t^24 := by
        have eq : (R (M.game.right e)).items.length =
            Fintype.card (M.game.Incoming (M.game.right e)) := by
          exact (R (M.game.right e)).size
        exact eq.le.trans (by convert small.2 (M.game.right e) using 1; congr!)
      exact lt_of_lt_of_le (Fin.isLt _) k⟩
    inj := by
      intro e f he eq
      have he' : code e = code f := congrArg Fin.val eq
      have changeKey (y : M.Y) (h' : M.game.right e = y) :
          code e = ((R y).rank ⟨e,h'⟩).val := by
        subst y
        rfl
      have aux := changeKey _ he
      exact congrArg Subtype.val ((R (M.game.right f)).rank.injective (Fin.ext (aux.symm.trans he'))) }

namespace Packet
variable {r : M.Input u a h} (P : Packet r) (H : Provider)
    [DecidableEq M.E] [DecidableEq M.Y] [DecidableEq r.R]
    [DecidableEq r.J] [DecidableEq r.Z]

noncomputable def tight (hu : 16 ≤ u) (ha : 225 ≤ a)
    (old : M.game.LocalSizes (u^8) a) (B : SmallCheck r) :
    Tight ((P.lowered H hu).next hu) u a :=
  { again (P.check H hu B) hu ha old with
    net := ((P.check H hu B).localCheck.row hu).presentation (P.source.address old) }

/-- Wire indices are computed from stored edge records, without
    recomputing the matchings or testing validity of any left label. -/
abbrev Wire (r : M.Input u a h) (B : SmallCheck r) :=
  Rows.Tape u (Check.Cell r B.I) B.C

def output (old : M.game.LocalSizes (u^8) a) (B : SmallCheck r)
    (record : Record r) (j : ZMod r.q) : Wire r B :=
  some (.inr ((P.source.address old).code record.1.2.1,
    some (.inr (.inl (record.1.1,record.2.2.2,Fin.last (r.d+1),j)))))

def produce (old : M.game.LocalSizes (u^8) a) (B : SmallCheck r) :=
  let T := (P.store H).1
  P.allEdges.load fun e =>
    let row := P.describe T e
    (row,(Index.field r.q).load (P.output old B row))

theorem stored (hu : 16 ≤ u) (ha : 225 ≤ a) (old : M.game.LocalSizes (u^8) a)
    (B : SmallCheck r) (e : Rows.Edge r) (j : ZMod r.q) :
    (P.allEdges.read (P.produce H old B) e).bind
      (fun z => (Index.field r.q).read z.2 j) =
      some ((P.tight H hu ha old B).net.wires e j) := by
  rw [produce,Index.reads]
  simp only [Option.some_bind,Index.reads,describe,store,Ports.stored,Option.getD_some]
  rfl

end Packet
end FlowShop.Game.Projection.Bundle.Apply.Work

