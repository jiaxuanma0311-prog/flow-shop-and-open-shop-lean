import EliminateReduction
import GapGameBounded

namespace SharpFlow.Advice
namespace Eliminate

open FlowShop FlowShop.Game FlowShop.Game.Projection

variable {E X Y H S I J : Type}
  {P z w top b h k : ℕ} [Fact P.Prime] [Fintype E]
  {F : Formula} {x v : Bits} {G : Projection E X Y H S}

def consistent (G : Projection E X Y H S) (B : G.Encoding (ZMod P) I J) :=
  ∃ (reg : X → I → ZMod P) (msg : Y → J → ZMod P),
    (∀ y, Valid (B.C y) B.o (reg y)) ∧
    ∀ e, reg (G.left e) ∘ B.idx e = msg (G.right e)

theorem reject_illegal {cutoff : ℕ}
    (chain : Built (predicate F x v k) G (2*w))
    (bad : ¬ ∀ y, ∃ a, G.valid y a) :
    Reply cutoff F x v k false := by
  apply Reply.reject
  intro sat
  obtain ⟨a,_,ok,_⟩ := chain.separates.1 sat
  exact bad (fun y => ⟨a y,ok y⟩)

theorem labels (chain : Built (predicate F x v k) G (2*w))
    (B : G.LocalWires (ZMod P) I J)
    {d : ℕ} (ports : G.Ports d)
    (legal : ∀ y, ∃ a, G.valid y a)
    (sat : Sat (predicate F x v k)) :
    consistent (G.parallel (4*z)) (B.joint ports (4*z) legal) := by
  obtain ⟨a,m,ha,hm⟩ := chain.separates.1 sat
  exact ⟨B.register ports a,B.message ports a m,
    fun _ => B.all_valid rfl (fun _ => B.lawful _ _ (ha _)),
    B.consistent ports a m ha hm⟩

variable [Nonempty E]

theorem repeated_no (chain : Built (predicate F x v k) G (2*w))
    (legal : ∀ y, ∃ a, G.valid y a) (hw : P ≤ w^z) (ds : G.RepetitionAt z)
    (unsat : ¬ Sat (predicate F x v k)) :
    (G.parallel (4*z)).Sound (1 / (P:ℝ)^2) := by
  have v0 := (G.robust_iff legal).mp (chain.separates.2 unsat)
  have r := ds _ (by positivity) v0
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,mul_one] at r
  exact G.repeated_sound (Fact.out : P.Prime).pos hw r

/-- One fixed encoding for both branches.  In particular the schedule
side need not be told the satisfiability status to choose its wiring. -/
theorem query_game (bound : Bounded (predicate F x v k) G top (2*w) b h)
    (B : G.LocalWires (ZMod P) I J)
    (legal : ∀ y, ∃ a, G.valid y a) (hw : P ≤ w^z) (ds : G.RepetitionAt z) :
    ∃ ports : G.Ports ((2*w)^(32*b)),
      (Sat (predicate F x v k) →
        consistent (G.parallel (4*z)) (B.joint ports (4*z) legal)) ∧
      (¬ Sat (predicate F x v k) →
        (G.parallel (4*z)).Sound (1 / (P:ℝ)^2)) := by
  obtain ⟨p⟩ := G.ports_exist (d:=(2*w)^(32*b)) bound.sizes.1
    (fun y => (bound.sizes.2 y).trans (Nat.pow_le_pow_right bound.positive
      (by have := bound.large; omega)))
  exact ⟨p,labels bound.built B p legal,repeated_no bound.built legal hw ds⟩

end Eliminate
end SharpFlow.Advice

