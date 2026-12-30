import GapGameWorkBuildLayers
import GapGameWorkBuildScales
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open SharpFlow.Advice SharpFlow.Advice.Eliminate.Literature
set_option synthInstance.maxSize 6000
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

variable {a t z : ℕ} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) {D : Provider p} (Q : Tables D)

/-- A terminal state before the last Boolean-to-verifier transformation.
    The accounting includes the NAND output and Round.due. -/
structure Result (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)
    (F : Eliminate.Formula) (x v : Bits) (k t a z : ℕ) where
  M : Bundle
  w : ℕ
  top : ℕ
  source : Source M (2*w) a
  bills : List ℕ
  tiny : ((2*w)^(32*a))^16 ≤ t+1
  scale : 16 ≤ 2*w
  enough : t+1 ≤ w^z
  chain : Bounded (Eliminate.predicate F x v k) M.game top (2*w) a (overhead a p.A)
  ceiling : top ≤ (F.input x v k).length^8
  size : (F.input x v k).length ≤ 2^(t+1)
  ds : M.game.RepetitionAt z
  cost : bills.sum ≤ total H D (F.input x v k).length a
  width_eq : w = width (t+1) z
  count : bills.length = depth (2*w) (F.input x v k).length
  top_eq : top = (2*w)^(8^bills.length)

section
variable (F : Eliminate.Formula) (x v : Bits) (k : ℕ)
    (ds : DS14) (ok : p.Fits a)
    (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1))

/-- No existential choice of scales, descriptions, interpolation
    weights, raw guard circuits, or successive game presentations. -/
noncomputable def realize : Result H D F x v k t a z := by
  have ha := ok.1
  have hb : 10 ≤ a := by omega
  have h₀ : 16 ≤ minimum p a := le_max_left _ _
  let w := width (t+1) z
  have scale := width_ok hb hz
    ((Nat.pow_le_pow_left (show 8 ≤ minimum p a by omega) _).trans large)
  have hw : minimum p a ≤ w :=
    (Nat.pow_le_pow_iff_left (by omega : z ≠ 0)).mp (large.trans scale.1)
  let N := (F.input x v k).length
  have hN : 2*w ≤ N := calc
    2*w ≤ (2*w)^(32*a) := Nat.le_self_pow (by omega) _
    _ ≤ ((2*w)^(32*a))^16 := Nat.le_self_pow (by decide) _
    _ ≤ _ := scale.2.2.trans lo
  let n := depth (2*w) N
  let top := (2*w)^(8^n)
  have bounds := depth_ok (by omega : 2 ≤ 2*w) hN
  have ht : 2 ≤ top := (show 2 ≤ 2*w by omega).trans (Nat.le_self_pow (by positivity) _)
  have vars := Eliminate.Compact.vars F x v k
  let first := start F x v k top a ht ha bounds.1
  let answer := produce H Q ok first (Bounded.start (Eliminate.predicate F x v k)
    (by omega) hb (vars.trans bounds.1)) bounds.2.1 vars n (2*w) (by omega) rfl
  exact ⟨answer.M,w,top,answer.source,answer.bills,scale.2.2,scale.2.1,scale.1,answer.chain,
    bounds.2.1,hi,repeat_at ds (by omega) answer.M,Layers.cost H answer bounds.2.2,
    rfl,answer.count,by rw [answer.count]⟩

include Q ds ok hz large lo hi in
theorem realized_query :
    ∃ (M : Bundle) (w top : ℕ) (s : Source M (2*w) a) (bills : List ℕ),
      ((2*w)^(32*a))^16 ≤ t+1 ∧ 16 ≤ 2*w ∧ t+1 ≤ w^z ∧
      Bounded (Eliminate.predicate F x v k) M.game top (2*w) a (overhead a p.A) ∧
      top ≤ (F.input x v k).length^8 ∧ M.game.RepetitionAt z ∧
      bills.sum ≤ total H D (F.input x v k).length a ∧
      s.state.order.E.items.length = Fintype.card M.E := by
  let r := realize H Q F x v k ds ok hz large lo hi
  exact ⟨r.M,r.w,r.top,r.source,r.bills,r.tiny,r.scale,r.enough,r.chain,r.ceiling,r.ds,
    r.cost,r.source.state.order.E.size⟩

end
namespace Result
variable {H : SharpFlow.Tests.Ports.Numbered.Provider} {F : Eliminate.Formula} {x v : Bits}
  {k : ℕ} (r : Result H D F x v k t a z)

def boolean : r.M.BooleanSize (2*r.w) a where
  I := r.source.state.P.I
  J := r.source.state.P.J
  net := r.source.state.P.net
  tape := by
    apply r.source.state.P.tape.trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by have := r.scale; omega) (by omega)
  index := r.source.state.P.index.trans (Nat.pow_le_pow_right (by have := r.scale;omega) (by omega))

/-- Direct terminal net, with the very same indexing as source.masks. -/
noncomputable def compact [Fact (t+1).Prime] :
    Eliminate.Compact F x v k t a (overhead a p.A) z :=
  ⟨r.M,r.w,r.top,r.boolean.verifier (t+1),r.tiny,r.scale,r.enough,r.chain,r.ceiling,r.size,r.ds⟩
end Result

#print axioms Result.compact
#print axioms realize
#print axioms realized_query
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
