import JointConsequence
import GapGameWorkExpenseFinal

namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec
open SharpFlow.Tests.Ports.Numbered CheckWork
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {p : Parameters} {a z d L c : ℕ} {A : Algorithm} {R : Quote.Solver}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

include H D in
theorem surcharge_small (a : ℕ) :
    Small (fun n => Work.Build.Expense.surcharge p n a) := by
  obtain ⟨_,P,k⟩ := Work.Build.Expense.polynomial H D a
  apply (eval_small P).mono
  intro n
  rw [←(k n).2]
  exact Nat.le_add_left _ _

def additional (pad : ℕ → ℕ) (s : Bits) : ℕ :=
  match s with
  | [] => 0
  | _ :: xs =>
    match Codec.count xs with
    | none => 0
    | some (i,_) => pad i

/-- Return the bit and its bill together. Reserve the dictionary
charges whenever a length header is read, even if no query follows. -/
def combine (S : Format) (test : ℕ → Bits → Bits → Bool)
    (solve : ℕ → Bits → Bits → Bool × ℕ)
    (testTime : ℕ → Bits → Bits → ℕ) (pad : ℕ → ℕ) (s : Bits) : Bool × ℕ :=
  match s with
  | [] => (false,1)
  | tag :: xs =>
    match Codec.count xs with
    | none => (false,32*(s.length+2)^2)
    | some (i,u) =>
      let branchCost : Bool × ℕ :=
        if tag then
          if u.length = S.tables i + S.proofs i then
            let x := u.take (S.tables i)
            let w := u.drop (S.tables i)
            (test i x w,testTime i x w)
          else (false,0)
        else
          if u.length = i + S.tables (Prime.Search.rowIndex i) then
            solve i (u.take i) (u.drop i)
          else (false,0)
      (branchCost.1,overheadTag i s.length + branchCost.2 +
        pad i)

private theorem account_pair (b : Bool) (p q : Prop) [Decidable p] [Decidable q]
    (u v : Bool × ℕ) (t pad : ℕ) :
    let z := if b then (if p then u else (false,0)) else (if q then v else (false,0))
    (z.1,t+z.2+pad) =
      ((if b then (if p then u.1 else false) else (if q then v.1 else false)),
         t+(if b then (if p then u.2 else 0) else (if q then v.2 else 0))+pad) := by
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split <;> rfl

private theorem header (b : Bool) (fallback : ℕ)
    (head : Option (ℕ × Bits)) (charge pad : ℕ → ℕ)
    (len₁ len₂ : ℕ → ℕ) (test solve : ℕ → Bits → Bool × ℕ) :
    (match head with
    | none => (false,fallback)
    | some (i,u) =>
      let z := if b then (if u.length = len₁ i then test i u else (false,0))
                else (if u.length = len₂ i then solve i u else (false,0))
      (z.1,charge i + z.2 + pad i)) =
    ((match head with
      | none => false
      | some (i,u) =>
        if b then (if u.length = len₁ i then (test i u).1 else false)
        else (if u.length = len₂ i then (solve i u).1 else false)),
     (match head with
      | none => fallback
      | some (i,u) => charge i + (if b then (if u.length = len₁ i then (test i u).2 else 0)
                            else (if u.length = len₂ i then (solve i u).2 else 0))) +
     (match head with
      | none => 0
      | some (i,_) => pad i)) := by
  rcases head with _ | ⟨i,u⟩
  · rfl
  exact account_pair b (u.length = len₁ i) (u.length = len₂ i)
    (test i u) (solve i u) (charge i) (pad i)

def credit (p : Parameters) (a : ℕ) := additional (fun i => Work.Build.Expense.surcharge p i a)

def paidAction (d L : ℕ) (R : Quote.Solver) :=
  combine format CheckWork.run (decideRow H Q ds ok hz d L R) (time verifier)
    (fun i => Work.Build.Expense.surcharge p i a)

theorem paid_eq (s : Bits) :
    paidAction H Q ds ok hz d L R s =
      (action H Q ds ok hz d L R s, meter H Q ds ok hz d L R s + credit p a s) :=
  by
    cases s with
    | nil => rfl
    | cons b xs =>
      exact header b (32*((b::xs).length+2)^2) (Codec.count xs)
        (fun i => overheadTag i (b::xs).length) (fun i => Work.Build.Expense.surcharge p i a)
        (fun i => numX i + numY i) (fun i => i + numX (Prime.Search.rowIndex i))
        (fun i u => (CheckWork.run i (u.take (numX i)) (u.drop (numX i)),
                     time verifier i (u.take (numX i)) (u.drop (numX i))))
        (fun i u => decideRow H Q ds ok hz d L R i (u.take i) (u.drop i))

theorem polynomial_action (matched : Quote.Matches R A) (fast : Quote.Timed R c) (L : ℕ) :
    ∃ e, ∀ d s, (paidAction H Q ds ok hz d L R s).2 ≤ (s.length+2)^e := by
  obtain ⟨u,bill⟩ := calls H Q ds ok hz matched fast L
  obtain ⟨v,charge⟩ := small_at (surcharge_small (D:=D) H a)
  obtain ⟨e,lim⟩ := (Small.par.pow u).add (Small.par.pow v)
  refine ⟨e,fun d s => ?_⟩
  rw [paid_eq]
  refine (Nat.add_le_add (bill d s) ?_).trans (lim s.length)
  cases s with
  | nil => exact Nat.zero_le _
  | cons b xs =>
    rw [credit,additional]
    cases h : Codec.count xs with
    | none => exact Nat.zero_le _
    | some t =>
      obtain ⟨i,u⟩ := t
      have eq := split_tag h
      exact charge _ i (by rw [List.length_cons]; omega)

end
end SharpFlow.Advice.Eliminate.Wiring
