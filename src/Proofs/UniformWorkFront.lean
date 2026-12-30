import UniformWorkGate
import UniformWorkDispatch
import JointAdjLink
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring
noncomputable section
set_option exponentiation.threshold 6000

variable {p : Parameters} {a z d L : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)


/-- Exactly the data reaching the unbounded reduction. None of the fields
requires the advice to pass the universal test. -/
structure Request (p : Parameters) (a z L : ℕ) where
  t : Codec.Data
  i : ℕ
  valid : Wiring.Range p a z L (t.F.input t.x t.v t.k).length i
  size : t.w.length = CheckWork.numX i

namespace Request

variable (b : Request p a z L)
def raw : Bits := b.t.F.input b.t.x b.t.v b.t.k
def input : W := .pair (bits b.raw) (encData b.t)
def result (d : ℕ) (R : Quote.Solver) :=
  evaluate H Q ds ok hz (F:=b.t.F) (x:=b.t.x) (v:=b.t.v) (k:=b.t.k)
    b.valid b.t.w d R

abbrev value (d : ℕ) (R : Quote.Solver) := (b.result H Q ds ok hz d R).1

end Request

private theorem select_bit {X : Type} (f : X → Bool × ℕ) (s : (Bool ⊕ X) × ℕ) :
    (Wiring.select f s).1 = s.1.elim id (fun x => (f x).1) := by
  unfold Wiring.select
  cases s.1 <;> rfl

private theorem branch_result {R : Quote.Solver} (d : ℕ)
    (b : Reader.Parsed) (i : ℕ)
    (h : cutoff p a z L < b.requestBits.length ∧ i = Prime.Search.rowIndex b.requestBits.length ∧
      b.view.w.length = CheckWork.numX i) :
    Wiring.branch H Q ds ok hz d L R i b =
      Request.result H Q ds ok hz
        (L:=L) ⟨b.view,i,above h.1 (h.2.1.trans (Prime.Search.query _).2.1),h.2.2⟩ d R := by
  unfold Wiring.branch
  dsimp only
  unfold Reader.Parsed.requestBits at h
  exact dif_pos h

def firstBit (r : Bool × ℕ) : W := W.bit r.1

private theorem branch_request {go : W → W} {R : Quote.Solver}
    (run : ∀ b : Request p a z L, go b.input = firstBit (b.result H Q ds ok hz d R))
    (b : Reader.Parsed) (i : ℕ)
    (h : cutoff p a z L < b.requestBits.length ∧ i = Prime.Search.rowIndex b.requestBits.length ∧
      b.view.w.length = CheckWork.numX i) :
    go (.pair (bits b.requestBits) (encData b.view)) =
      firstBit (Wiring.branch H Q ds ok hz d L R i b) := by
  exact (run ⟨b.view,i,above h.1 (h.2.1.trans (Prime.Search.query _).2.1),h.2.2⟩).trans
    (congrArg firstBit (branch_result H Q ds ok hz d b i h).symm)

private theorem gate_select (B : Nat) (go : W → W) (x t : Bits)
    (fn : Reader.Parsed → Bool × ℕ)
    (run : ∀ b : Reader.Parsed, B < x.length → b.requestBits = x → b.view.w = t →
      go (.pair (bits x) (encData b.view)) = firstBit (fn b)) :
    gateProgram B go (.pair (.nat x.length) (bits (x++t))) =
      firstBit (Wiring.select fn (Sampling.Flexible.Tagged.stage B x.length x t)) := by
  unfold firstBit
  rw [select_bit]
  exact gate_value B go x t _ run

private theorem lift_row {go : W → W} {R : Quote.Solver}
    (run : ∀ b : Request p a z L, go b.input = firstBit (b.result H Q ds ok hz d R))
    (x t : Bits) (len : t.length = CheckWork.numX (Prime.Search.rowIndex x.length)) :
    gateProgram (cutoff p a z L) go (.pair (.nat x.length) (bits (x++t))) =
      firstBit (decideRow H Q ds ok hz d L R x.length x t) := by
  let fn := Wiring.branch H Q ds ok hz d L R (Prime.Search.rowIndex x.length)
  exact gate_select (cutoff p a z L) go x t fn (by
    intro b big parsed adv
    have h : cutoff p a z L < b.requestBits.length ∧
        Prime.Search.rowIndex x.length = Prime.Search.rowIndex b.requestBits.length ∧
        b.view.w.length = CheckWork.numX (Prime.Search.rowIndex x.length) :=
      ⟨by rwa [parsed],by rw [parsed],by rwa [adv]⟩
    have ans := branch_request H Q ds ok hz run b _ h
    rw [parsed] at ans
    exact ans)


/-- Structural composition. The input to the remaining construction is
one parsed record with a certified index. There is no timing premise. -/
theorem front (h : CheckOps m) {go : W → W} {R : Quote.Solver}
    (hg : m.poly go)
    (run : ∀ b : Request p a z L, go b.input = firstBit (b.result H Q ds ok hz d R)) :
    ∃ prog, m.poly prog ∧ ∀ x, prog (bits x) =
      W.bit (paidAction H Q ds ok hz d L R x).1 := by
  obtain ⟨prog,hp,out⟩ := dispatch_program h (gate_poly h (cutoff p a z L) hg)
    (fun q x t => (decideRow H Q ds ok hz d L R q x t).1)
    (lift_row H Q ds ok hz run)
  refine ⟨prog,hp,fun x => ?_⟩
  rw [paid_eq]
  exact out x

def languages (D : Class) (s : Set Bits) := (fun x => x ∈ s) ∈ D

theorem membership {r : Bits → Bool × ℕ}
    (run : ∃ prog, m.poly prog ∧ ∀ x, prog (bits x) = W.bit (r x).1) :
    languages D {x | (r x).1 = true} := by
  obtain ⟨prog,hp,hw⟩ := run
  exact m.accepts hp (fun x => by rw [hw]; rfl)

end
end SharpFlow.Advice.Eliminate.UniformWork
