import GapGameWorkExpenseTrace
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
open SharpFlow.Advice SharpFlow.Advice.Eliminate.Literature
set_option synthInstance.maxSize 6000
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

variable {a t z N : ℕ} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) {D : Provider p} (Q : Tables D)

structure Statement (prior : List ℕ) (p : Parameters) (N a : ℕ) where
  items : List Entry
  aligned : items.map Entry.prior = prior
  bounded : ∀ e ∈ items, Within (limitSize p N a) e
  short : items.length ≤ N

def readBound (p : Parameters) (N a : ℕ) := N * (8 * (limitSize p N a)^5)
def surcharge (p : Parameters) (N a : ℕ) := N * (102 * (limitSize p N a)^6)
def combined (D : Provider p) (N a : ℕ) := Build.total H D N a + surcharge p N a

namespace Statement
variable {prior : List ℕ} (r : Statement prior p N a)

def accesses := (r.items.map Entry.accesses).sum
def extra := (r.items.map (fun e => e.answer.cost)).sum

theorem sum_bound (f : Entry → ℕ) (m : ℕ) (h : ∀ e ∈ r.items, f e ≤ m) :
    (r.items.map f).sum ≤ N * m := by
  have eq := (r.items.map f).sum_le_card_nsmul m (by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact h e he)
  rw [smul_eq_mul,List.length_map] at eq
  exact eq.trans (Nat.mul_le_mul_right _ r.short)

theorem reads : r.accesses ≤ readBound p N a :=
  r.sum_bound _ _ (fun e h => (r.bounded e h).1)

theorem cost : r.extra ≤ surcharge p N a :=
  r.sum_bound _ _ (fun e h => (r.bounded e h).2.1)
end Statement

theorem polynomial (D : Provider p) (a : ℕ) :
    ∃ R W : Polynomial ℕ, ∀ N, readBound p N a = R.eval N ∧ combined H D N a = W.eval N := by
  obtain ⟨F,f⟩ := Build.polynomial_total H D a
  let B := ((Polynomial.X + 1 : Polynomial ℕ)^(1+8*(overhead a p.A)+240*a))^(p.A+1)
  refine ⟨Polynomial.X*(Polynomial.C (8:ℕ)*B^5),
    F + Polynomial.X*(Polynomial.C (102:ℕ)*B^6),fun N => ?_⟩
  simp only [combined,readBound,surcharge,limitSize,cap,B,f,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,and_self]

section
variable (F : Eliminate.Formula) (x v : Bits) (k : ℕ)
    (ds : DS14) (ok : p.Fits a)
    (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1))

noncomputable def account :
    Statement (realize H Q F x v k ds ok hz large lo hi).bills p (F.input x v k).length a := by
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
  let c := Bounded.start (Eliminate.predicate F x v k)
    (by omega : 1 ≤ top) hb (vars.trans bounds.1) (h:=overhead a p.A)
  have order := show minimum p a ≤ 2*w by omega
  have fit := matches_output H Q ok first c bounds.2.1 vars n (2*w) order rfl
  have count := (produce H Q ok first c bounds.2.1 vars n (2*w) order rfl).count
  refine ⟨_,fit.1,fit.2,?_⟩
  have size := congrArg List.length fit.1
  rw [List.length_map,count] at size
  exact size.le.trans bounds.2.2

/-- The actual realized computation and the two additional charges
    use identical ordinary bills in identical order. -/
theorem realized_cost :
    let r := realize H Q F x v k ds ok hz large lo hi
    let report := account H Q F x v k ds ok hz large lo hi
    report.items.map Entry.prior = r.bills ∧
    report.accesses ≤ readBound p (F.input x v k).length a ∧
    report.extra ≤ surcharge p (F.input x v k).length a ∧
    r.bills.sum + report.extra ≤ combined H D (F.input x v k).length a := by
  let r := realize H Q F x v k ds ok hz large lo hi
  let report := account H Q F x v k ds ok hz large lo hi
  exact ⟨report.aligned,report.reads,report.cost,Nat.add_le_add r.cost report.cost⟩
end
#print axioms realized_cost
#print axioms polynomial
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
