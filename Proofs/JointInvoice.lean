import JointInvoiceEmit
import SearchWorkLinkRun
import JointNatural

namespace SharpFlow.Advice.Eliminate.Wiring.Invoice
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Sampling.Flexible Sampling.Flexible.Tagged
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

variable (emit : Generator) (write : ∀ n, (emit n).1.size+1 ≤ (emit n).2)
variable {m n : ℕ}

/-- Emit the three dense columns once. The search uses the same
    arrays that supply the input charges. -/
def run (xs : List Clause) : Bool × ℕ :=
  let data := (adapt xs).toArray
  let atIndex := fun i : Cl (countRows xs) => data[i.val]?.getD taut
  let a := fun i => (atIndex i).1
  let b := fun i => (atIndex i).2.1
  let c := fun i => (atIndex i).2.2
  let all := pool a b c
  let l := columnRun all a
  let r := columnRun all b
  let s := columnRun all c
  let result := Work.Link.run (feed emit) (atRow l.1) (atRow r.1) (atRow s.1)
  (result.1,5*xs.length+2+all.length+l.2+r.2+s.2+result.2)

def Solves : Prop :=
  ∃ b e : ℕ, ∀ xs : List Clause, ((run emit xs).1 = true ↔ SAT xs) ∧
    (run emit xs).2 ≤ b*(xs.length+1)^e

omit write in
theorem mono {r s : Work.Rates} (z : ℕ) (h : Work.reserve r z ≤ Work.reserve s z) :
    Work.invoice r z ≤ Work.invoice s z :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)

include write

theorem measured (a b c : Cl n → Literal m) :
    let u := Work.Link.run (feed emit) a b c
    let v := Work.decide (format.runner (circuit emit)) a b c
    u.1 = v.out ∧ u.2 ≤ Work.invoice (prices format (ticks emit)) v.visits := by
  have h := Work.Link.run_ok (feed emit) a b c
  dsimp only at h ⊢
  rw [feed_eq] at h
  refine ⟨h.1,h.2.trans ?_⟩
  exact mono _ (reserve_le emit write _)

theorem run_ok (xs : List Clause) :
    let v := Wiring.cnf (circuit emit) xs
    (run emit xs).1 = v.out ∧ (run emit xs).2 ≤
      preparation xs + Work.invoice (prices format (ticks emit)) v.visits := by
  let u := Uniform.input xs
  let ns := pool u.1 u.2.1 u.2.2
  have h := measured emit write (column ns u.1) (column ns u.2.1) (column ns u.2.2)
  exact ⟨h.1,Nat.add_le_add_left h.2 (preparation xs)⟩

theorem standard (h : StandardCNF (circuit emit) (ticks emit)) : Solves emit := by
  obtain ⟨b,e,ok⟩ := h
  refine ⟨b,e,fun xs => ?_⟩
  have r := run_ok emit write xs
  exact ⟨(iff_of_eq (congrArg (· = true) r.1)).trans (ok xs).1,
    r.2.trans (ok xs).2⟩

theorem complete (fast : CheckWork.Small (fun n => (emit n).2))
    {f : Bits → Bool} (sim : Evaluates (fun n => (emit n).1) f)
    (transfer : ∀ (C : ℕ → Net Port) (e : ℕ) (time : ℕ → ℕ),
      Evaluates C f → (∀ n, (C n).size ≤ (n+2)^e) → CheckWork.Small time →
      Covered C time ∧ StandardCNF C time) : Solves emit := by
  obtain ⟨e,lim⟩ := fast
  have size (n : ℕ) : (circuit emit n).size ≤ (n+2)^e :=
    (Nat.le_succ _).trans ((write n).trans (lim n))
  exact standard emit write (transfer (circuit emit) e (ticks emit) sim size ⟨e,lim⟩).2

#print axioms complete
end SharpFlow.Advice.Eliminate.Wiring.Invoice
