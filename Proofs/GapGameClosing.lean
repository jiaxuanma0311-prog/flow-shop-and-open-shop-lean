import GapGameEntries
import RouteGateTransfer
import RouteScalarOutput
import EliminateGateQuery
import JointPoint

namespace SharpFlow.Advice.Eliminate.Closing
open FlowShop FlowShop.CurrentPaths FlowShop.Game FlowShop.Game.Projection
open Traversal
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2600000

/-- Shared hypotheses. The entropy input consists only of the two
    estimates for a single good seed class. -/
structure Context (a h z : ℕ) (B H : ℝ) where
  large : 225 ≤ a
  ex : 25+8*a ≤ 6*h
  hz : 1024*a ≤ z
  decoder : Bundle.LocalChecks a h
  repeatBound : ∀ M : Bundle, M.game.RepetitionAt z
  graphs : GraphTheorem
  start : ℕ
  point : ∀ i, start ≤ i+2 →
    ∀ R : Raw (i+2) (2^(Joint.Family.D 26 (i+2))) (Domain i),
      Ready (by decide : 2 ≤ 26) (by omega) R → Claims R → Pointwise R B H

variable {a h z d L k cutoff : ℕ} {B H : ℝ}
    {F : Formula} {x v : Bits}

def Context.sources (C : Context a h z B H) : Sources a h z B H :=
  Sources.from_local C.large C.ex C.hz C.decoder C.repeatBound C.graphs
    (max C.start (Joint.Orders.threshold 26)) fun i big R ready claims =>
      ready.orders ((le_max_right _ _).trans big)
        (C.point i ((le_max_left _ _).trans big) R ready claims)

/-- A concrete call either does no matrix work, or executes the
    indexed array implementation. It is fixed before the algorithm. -/
inductive Call where
  | direct (b : Bool)
  | routed (m : MatrixInput)

def Call.operands (d : ℕ) (A : Algorithm) : Call → ℕ × ℕ
  | .direct b => (if b then 0 else 1, 0)
  | .routed m =>
    let machines := (m.data.prepare m.valid).roster.length
    ((4*d*512^2)*⌊A.time machines m.n m.numeric⌋₊,
      1*m.P^3*volume machines m.n m.P)

def Call.reply (c : Call) (d : ℕ) (A : Algorithm) : Bool :=
  decide ((operands d A c).1 ≤ (operands d A c).2)

def Call.charge : Call → ℕ
  | .direct _ => 0
  | .routed m => m.cost

def Call.scalar : Call → ℕ
  | .direct _ => 0
  | .routed m =>
    let data := m.data.prepare m.valid
    let visits := (data.orderCost data.roster).1
    let powers := (visits.map data.power).sum
    (∑ j ∈ Finset.range m.n, ∑ i ∈ Finset.range m.P, ∑ k ∈ Finset.range m.P,
      m.data.atLetter m.tape m.width m.P j i k) +
       (25*data.emit.2 + powers + 4*data.emit.1.flatten.length + data.roster.length)

theorem Call.direct_reply (b : Bool) : (Call.direct b).reply d = fun _ => b := by
  funext A
  cases b <;> simp [Call.reply,Call.operands]

theorem Call.routed_reply (m : MatrixInput) : (Call.routed m).reply d = m.query d := rfl

def Valid (cutoff L a h z d : ℕ) (F : Formula) (x v : Bits) (k : ℕ) (c : Call) :=
  MatrixPlan cutoff L a h z d F x v k (c.reply d) c.charge ∧
    c.scalar ≤ c.charge ∧
    match c with
    | .direct _ => True
    | .routed m => m.P = Prime.row (F.input x v k).length + 2 ∧
        (m.data.prepare m.valid).fullSpectrum

theorem concrete {answer : Algorithm → Bool} {cost : ℕ}
    (p : MatrixPlan cutoff L a h z d F x v k answer cost) :
    ∃ c : Call, Valid cutoff L a h z d F x v k c ∧ c.reply d = answer ∧ c.charge = cost := by
  cases p with
  | small short =>
    let b := (allBits k).any (fun w => F.sat x (v++w))
    exact ⟨.direct b,⟨by rw [Call.direct_reply]; exact .small short,le_rfl,trivial⟩,
      Call.direct_reply b,rfl⟩
  | illegal g bad =>
    exact ⟨.direct false,⟨by rw [Call.direct_reply]; exact .illegal g bad,le_rfl,trivial⟩,
      Call.direct_reply false,rfl⟩
  | matrix g prime p legal inner outer si so large threshold R ki ui entropy =>
    let m : MatrixInput := {
      n := g.jobs p legal _ WalkPort WalkPort
      P := _
      tape := Fintype.card g.Tape
      width := Fintype.card g.Readout
      A := Slot (g.enc p legal).o
      K := ZMod _
      data := g.wired p legal inner outer R.family
      valid := (g.wired_ok p legal inner outer R.family).valid }
    letI : DecidableEq m.K := m.dec
    have reply : (Call.routed m).reply d = g.test p legal inner outer R.family 1 d :=
      g.query_agrees p legal inner outer R.family 1 d
    have cost : (Call.routed m).charge = g.charge p legal inner outer R.family :=
      g.trace_charge p legal inner outer R.family
    have cover : (m.data.prepare m.valid).fullSpectrum := by
      change ((g.wired p legal inner outer R.family).prepare
        (g.wired_ok p legal inner outer R.family).valid).fullSpectrum
      rw [(g.wired_ok p legal inner outer R.family).agree]
      exact (Tests.table g.game (g.enc p legal) (g.system p legal).linearTest inner outer).spectrum
        (Tests.paths g.game (g.enc p legal) (g.system p legal).linearTest inner outer R.family)
    refine ⟨.routed m,⟨?_,?_,prime,cover⟩,reply,cost⟩
    · rw [reply,cost]
      exact .matrix g prime p legal inner outer si so large threshold R ki ui entropy
    · exact Nat.add_le_add_left ((m.data.prepare m.valid).scalar_output cover) _

theorem Context.prepare (C : Context a h z B H) (fit : Fits B H d)
    (w : Bits) (ok : clear (F.input x v k).length w) :
    ∃ c : Call, Valid (C.sources.cutoff L) L a h z d F x v k c ∧
      c.scalar ≤ ((F.input x v k).length+2)^MatrixPlan.degree h z := by
  obtain ⟨_,_,p⟩ := C.sources.measured_test (L:=L) fit F x v k w ok
  obtain ⟨c,hc,_,_⟩ := concrete p
  exact ⟨c,hc,hc.2.1.trans hc.1.bound⟩

#print axioms Context.prepare
end
end SharpFlow.Advice.Eliminate.Closing
