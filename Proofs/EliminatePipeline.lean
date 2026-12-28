import EliminateGame
import RouteReduction

namespace SharpFlow.Advice
namespace Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
open FlowShop.OpenShop.Global.Assembly.Construction (Cl Var)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

set_option synthInstance.maxSize 1200

/-- Evidence about the concrete matrix and output of a candidate
approximation algorithm.  No assumption on either optimum is included. -/
inductive Scheduled {E X Y H S I J : Type}
    {t : ℕ} [Fact (t+1).Prime] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y]
    (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J) : Bool → Prop where
  | mk {T Ω Z U : Type} [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
      [DecidableEq Y] [AddCommGroup T] [Fintype Ω] [Nonempty Ω] [Fintype T]
      [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
      (R : ∀ u e, T →+ space G B u e)
      (inner : T × Ω → Z → T × Ω)
      (outer : ∀ y, Base G B y × Paths (T × Ω) Z t → U →
        Base G B y × Paths (T × Ω) Z t)
      (f : Tests.Family (t+1) Ω)
      (onto : ∀ u e, Function.Surjective (R u e))
      (imix : Walk.Mixing (Walk.transition inner) (1/32))
      (omix : ∀ y, letI : Nonempty (Tests.Incoming G y) := populated G y
        Walk.Mixing (Walk.transition (outer y)) (1/32))
      {p d C b g : ℕ} {s : Grid}
      (big : 512 ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
      (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) p d f.size (t+1))
      (jobs : Fintype.card (Job G B T Ω Z U) ≤ 2^(b*(t+1)))
      (param : let r := reduction G B R inner outer f
               let m := (selected G B R inner outer f).count
               let n := Fintype.card (Job G B T Ω Z U)
               g ∈ ({height r.matrix m n, Nat.log 2 (variation r.matrix m n + 2),
                 Nat.log 2 m} : Finset ℕ))
      (out : Compose.Schedule (reduction G B R inner outer f).matrix s
        (selected G B R inner outer f).count (Fintype.card (Job G B T Ω Z U)) C)
      (approx : ∀ u L, Compose.Schedule (reduction G B R inner outer f).matrix u
        (selected G B R inner outer f).count (Fintype.card (Job G B T Ω Z U)) L →
        5*(b+4+2)*(4*d*512^2)*C ≤ p*(g+1)*L) :
      Scheduled G B (decide ((4*d*512^2)*C ≤ p*(t+1)^3*
        volume (selected G B R inner outer f).count (Fintype.card (Job G B T Ω Z U)) (t+1)))

set_option maxHeartbeats 1200000 in
theorem Scheduled.reply {E X Y H S I J : Type} {t : ℕ} [Fact (t+1).Prime]
    [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
    {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
    {k cutoff : ℕ} {F : Formula} {x v : Bits} {out : Bool}
    (data : Scheduled G B out)
    (good : Sat (predicate F x v k) → consistent G B)
    (bad : ¬ Sat (predicate F x v k) → G.Sound (1 / ((t+1:ℕ):ℝ)^2)) :
    Reply cutoff F x v k out := by
  cases data with
  | mk R inner outer f onto imix omix big hp ratio bound jobs param out approx =>
    refine Reply.scheduled (reduction G B R inner outer f) big hp ratio
      ((selected G B R inner outer f).machine_bound jobs) param out approx ?_ ?_
    · intro sat
      obtain ⟨left,right,hv,hc⟩ := good sat
      exact Tests.completeness G B R inner outer f left right hv hc
    · intro no
      exact Tests.soundness G B R inner outer f (bad no) onto imix omix big hp ratio bound out

/-- Local inputs needed for a decision-program execution.  The SAT
predicate is the gate formula being queried, with its prefix fixed. -/
inductive Execution (cutoff : ℕ) (F : Formula) (x v : Bits) (k : ℕ) : Bool → Prop where
  | small (short : (F.input x v k).length ≤ cutoff) :
      Execution cutoff F x v k ((allBits k).any (fun z => F.sat x (v++z)))
  | reject {E X Y H S : Type} [Fintype E] {G : Projection E X Y H S} {w : ℕ}
      (chain : Built (predicate F x v k) G (2*w))
      (bad : ¬ ∀ y, ∃ a, G.valid y a) : Execution cutoff F x v k false
  | large {E X Y H S I J : Type}
      [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
      {G : Projection E X Y H S} {t w z b h top : ℕ} [Fact (t+1).Prime]
      (bound : Bounded (predicate F x v k) G top (2*w) b h)
      (B : G.LocalWires (ZMod (t+1)) I J)
      (legal : ∀ y, ∃ a, G.valid y a) (hw : t+1 ≤ w^z) (ds : G.RepetitionAt z)
      (ports : G.Ports ((2*w)^(32*b))) {result : Bool}
      (run : Scheduled (G.parallel (4*z)) (B.joint ports (4*z) legal) result) :
      Execution cutoff F x v k result

theorem Execution.reply {cutoff k : ℕ} {F : Formula} {x v : Bits} {out : Bool}
    (run : Execution cutoff F x v k out) :
    Reply cutoff F x v k out := by
  cases run with
  | small h => exact Reply.small h
  | reject chain bad => exact reject_illegal chain bad
  | large bound B legal hw ds ports result =>
    exact result.reply (labels bound.built B ports legal) (repeated_no bound.built legal hw ds)

structure Pipeline (A : Advised) (cutoff : ℕ) : Prop where
  good : ∀ i, ∃ t, A.valid i t
  run : ∀ (F : Formula) (x v : Bits) (k : ℕ) (t : Bits),
    A.valid (A.row (F.input x v k).length) t →
    Execution cutoff F x v k (Program.run [] (F.input x v k ++ t)
      (A.decision (F.input x v k).length))

def Pipeline.implements {A : Advised} {cutoff : ℕ} (h : Pipeline A cutoff) :
    Implements A cutoff :=
  ⟨h.good, fun F x v k t ht => (h.run F x v k t ht).reply⟩

theorem pipeline_cnf {A : Advised} {cutoff r d : ℕ} (h : Pipeline A cutoff)
    (B : Budget A d) (H : RowBound A r) :
    ∃ C, ∀ m n : ℕ, ∀ a b c : Cl n → Literal m,
      (decideCNF A h.implements.spec a b c = true ↔ Satisfiable a b c) ∧
      cnfCharge A h.implements.spec a b c ≤ C * (m+n+1)^(2*d+2) :=
  routes_to_cnf h.implements B H

end Eliminate
end SharpFlow.Advice

