import UniformWorkRequest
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

namespace PartialRun

/-- Test the two immediate answers, forwarding a suspended record exactly
once. The stored record is a pair, so there is no ambiguous bit pattern. -/
def resume (next : W → W) (u : W) : W :=
  if u = .bit false then .bit false
  else if u = .bit true then .bit true
  else next u

theorem resume_poly {next : W → W} (hn : m.poly next) : m.poly (resume next) := by
  have no := m.const (.bit false)
  have yes := m.const (.bit true)
  apply native_congr (m.branch (m.eq m.identity no) no (m.branch (m.eq m.identity yes) yes hn))
  intro s
  simp only [resume,W.ok,decide_eq_true_eq]

theorem resume_value {next : W → W} {d : ℕ} {R : Quote.Solver}
    (onLarge : ∀ b : Request p a z L, cutoff p a z L < b.raw.length →
      next (b.prepared H Q ds ok hz) = firstBit (b.result H Q ds ok hz d R))
    {answer : Nat → Quote.Solver → Bool} {w : W}
    (spec : Reports H Q ds ok hz L w answer) :
    resume next w = W.bit (answer d R) := by
  rcases spec with direct | ⟨b,gt,out,eq⟩
  · rw [direct d R]
    cases answer d R <;> rfl
  · rw [out,eq d R]
    have res : resume next (b.prepared H Q ds ok hz) = next (b.prepared H Q ds ok hz) := by
      simp only [resume,Request.prepared,reduceCtorEq,↓reduceIte]
    rw [res]
    exact onLarge b gt

theorem resume_program (h : CheckOps m) {next : W → W} {R : Quote.Solver}
    (hn : m.poly next)
    (onLarge : ∀ b : Request p a z L, cutoff p a z L < b.raw.length →
      next (b.prepared H Q ds ok hz) = firstBit (b.result H Q ds ok hz d R)) :
    ∃ prog, m.poly prog ∧ ∀ x, prog (bits x) = W.bit (paidAction H Q ds ok hz d L R x).1 := by
  obtain ⟨g,hg,run⟩ := prepare_or_answer H Q ds ok hz h L
  exact ⟨_,m.compose hg (resume_poly hn),fun x => resume_value H Q ds ok hz onLarge (run x)⟩

#print axioms resume_program
end PartialRun
end
end SharpFlow.Advice.Eliminate.UniformWork
