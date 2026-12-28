import JointActual
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {i k q a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

open SharpFlow.Tests.Ports.Numbered
variable {R : Quote.Solver} {c : ℕ}


def select {X : Type} (f : X → Bool × ℕ) (u : (Bool ⊕ X) × ℕ) : Bool × ℕ :=
  match u.1 with
  | .inl b => (b,u.2)
  | .inr x =>
    let result := f x
    (result.1,u.2 + result.2)

theorem select_ok {X : Type} (f : X → Bool × ℕ) (g : X → Bool)
    (u : (Bool ⊕ X) × ℕ) {a b : ℕ} (left : u.2 ≤ a)
    (right : ∀ x, u.1 = .inr x → (f x).1 = g x ∧ (f x).2 ≤ b) :
    (select f u).1 = u.1.elim id g ∧ (select f u).2 ≤ a+b := by
  unfold select
  cases h : u.1 with
  | inl x => exact ⟨rfl,left.trans (Nat.le_add_right _ _)⟩
  | inr x => exact ⟨(right x h).1,Nat.add_le_add left (right x h).2⟩

def decideRow (d L : ℕ) (R : Quote.Solver) (q : ℕ) (x t : Bits) : Bool × ℕ :=
  select (branch H Q ds ok hz d L R (Prime.Search.rowIndex q))
    (Sampling.Flexible.Tagged.stage (cutoff p a z L) q x t)

theorem row_bound (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (d L q : ℕ) (x t : Bits) :
    let B := cutoff p a z L
    let out := decideRow H Q ds ok hz d L R q x t
    out.1 = checkedLookup B (mainBranch H Q ds ok hz d L (Quote.canonical A)) q x t ∧
    out.2 ≤ 4*(x.length+t.length)+7+2^B*(4*B+5) + allowance H D a z c q := by
  intro B out
  have fee := stage_cost B q x t
  rw [stage_eval]
  refine select_ok (branch H Q ds ok hz d L R (Prime.Search.rowIndex q))
    (mainBranch H Q ds ok hz d L (Quote.canonical A) (Prime.Search.rowIndex q))
    (Sampling.Flexible.Tagged.stage B q x t) (b:=allowance H D a z c q) fee ?_
  intro u h
  have r := branch_ok H Q ds ok hz matchTime time d L (Prime.Search.rowIndex q) u
  have l := stage_transfer h
  have eq : (u.view.F.input u.view.x u.view.v u.view.k).length = q :=
    (congrArg List.length l.2.2.1).trans l.2.1.symm
  have charged := r.2
  rw [eq] at charged
  exact ⟨r.1,charged⟩

end
end SharpFlow.Advice.Eliminate.Wiring
