import GapGameWorkStage

namespace FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered
variable {M : Bundle} {u a h top N : ℕ} {V : Type} [Fintype V]
  {φ : (V → Bool) → Bool}

def cap (N a h : ℕ) := (N+1)^(1+8*h+240*a)

theorem cap_pos : 1 ≤ cap N a h := Nat.pow_pos (by omega)

theorem edge_cap {t : ℕ} (c : Bounded φ M.game top t a h)
    (high : top ≤ N^8) (base : Fintype.card V ≤ N) :
    Fintype.card M.E ≤ cap N a h :=
  (c.le_polynomial high base).trans ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem left_cap (cov : Covered M) : Fintype.card M.X ≤ Fintype.card M.E := by
  apply Fintype.card_le_of_surjective M.game.left
  intro x
  exact ⟨(cov x).some.val,(cov x).some.property⟩

theorem length_cap (high : top ≤ N^8) (hs : u^8 ≤ top) :
    length (u^8) a ≤ cap N a h := by
  have lt := Nat.pow_le_pow_left (hs.trans high) (30*a)
  rw [←pow_mul N] at lt
  exact lt.trans ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

namespace Packet
variable {r : M.Input u a h} (P : Packet r)
structure Sizes (P : Packet r) (N : ℕ) : Prop where
  old : P.source.E.items.length ≤ cap N a h
  vertices : P.source.X.items.length ≤ cap N a h
  queries : P.rows.items.length ≤ cap N a h
  fibres : P.Z.items.length ≤ cap N a h
  degree : degreeOf u ≤ cap N a h
  field : r.q ≤ cap N a h
  output : P.allEdges.items.length ≤ cap N a h
  circuit : length (u^8) a ≤ cap N a h

theorem sizes (hu : 16 ≤ u) (cov : Covered M)
    (c : Bounded φ M.game top (u^8) a h) (exp : 25+8*a ≤ 6*h)
    (high : top ≤ N^8) (hs : u^8 ≤ top) (base : Fintype.card V ≤ N) :
    Sizes P N := by
  have g : Bounded φ (r.next hu).game top u a h :=
    c.reduce r.D r.good r.dec r.step r.perm r.gap hu r.ds
      (r.coding hu) r.queries r.seeds exp r.pr r.limit
  have e := edge_cap (M:=M) c high base
  have n := edge_cap (M:=r.next hu) g high base
  have eq : P.allEdges.items.length = degreeOf u * (r.q * P.rows.items.length) := by
    simp only [allEdges,Index.prod,Index.fin,List.length_product,List.length_finRange]
    rw [(Index.field r.q).size,ZMod.card]
  have size : P.allEdges.items.length ≤ cap N a h := by
    rw [Index.size]
    exact n
  have d : 0 < degreeOf u := by have := (degreeOk hu).2;omega
  have z : 0 < P.rows.items.length := by rw [Index.size]; exact Fintype.card_pos
  have q := (inferInstance : Fact r.q.Prime).out.pos
  have right := (Nat.le_mul_of_pos_left (r.q*P.rows.items.length) d).trans (eq.ge.trans size)
  have rows := (Nat.le_mul_of_pos_left P.rows.items.length q).trans right
  have tail := Fintype.card_le_of_surjective r.D.compose.right r.D.compose.onto
  refine ⟨P.source.E.size.le.trans e,P.source.X.size.le.trans ((left_cap cov).trans e),
    rows,?_,?_,(Nat.le_mul_of_pos_right _ z).trans right,size,length_cap high hs⟩
  · rw [Index.size]
    exact tail.trans (P.rows.size.ge.trans rows)
  exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos q z)).trans (eq.ge.trans size)

end Packet
end FlowShop.Game.Projection.Bundle.Apply.Work

