import RouteLedger
import JointPrime

namespace SharpFlow.Advice.Eliminate
namespace Prime

/-- For the actual prime chosen from the SAT query length. -/
theorem radix_bound (q : ℕ) : 2^(row q + 2) ≤ (q+2)^4 := by
  have h : 2^(q-1).log2 ≤ q+1 := by
    by_cases z : q-1 = 0
    · simp [z]
    exact (Nat.log2_self_le z).trans (by omega)
  have s : 2^bits q ≤ (q+2)^2 := by
    rw [bits,pow_succ]
    nlinarith
  rw [label]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (bounds q).2.2).trans ?_
  rw [slots,Nat.mul_comm 2,pow_mul]
  exact (Nat.pow_le_pow_left s 2).trans_eq (by rw [←pow_mul])

theorem convert_charge {q P e m c : ℕ}
    (size : m ≤ 2^(e*P)) (prime : P = row q + 2) (h : c ≤ 1024*m^10) :
    c ≤ (q+2)^(10+40*e) := by
  have b : m ≤ (q+2)^(4*e) := by
    rw [prime,Nat.mul_comm e,pow_mul] at size
    rw [pow_mul]
    exact size.trans (Nat.pow_le_pow_left (radix_bound q) e)
  have a : 1024 ≤ (q+2)^10 := Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 10
  refine h.trans ((Nat.mul_le_mul a (Nat.pow_le_pow_left b 10)).trans_eq ?_)
  rw [pow_add,← pow_mul,show 4*e*10 = 40*e by ring]
end Prime
end SharpFlow.Advice.Eliminate

namespace SharpFlow.Advice.Eliminate.Compact
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 2800000
variable {F : Formula} {x v : Bits} {k t b h z : ℕ} [Fact (t+1).Prime]
variable (g : Compact F x v k t b h z)
variable (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ a, g.M.game.valid y a)
variable {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
    [DecidableEq (Fin (4*z) → g.M.Y)]
variable
    (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
    (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
    (f : Tests.Family (t+1) Ω)

/-- A cached ordinary letter takes a constant number of indexed reads
    per visit. A key comparison uses two mixed-radix keys. The allowances
    include construction of the roster, one precomputed power per level
    and the output entries. The assumed unit-cost inputs are indexed
    circuit predicates, walk transitions, adjusted paths and numberings.
    No construction cost for these inputs or algorithm A is charged. -/
def charge :=
  let a := g.selectedRows p legal inner outer f
  g.prep p legal outer + 64*(a.roster.length + a.emit.2 + a.emit.1.flatten.length)

theorem charge_machines :
    g.charge p legal inner outer f ≤
      1024*(g.billMachines p legal inner outer f)^10 := by
  let a := g.selectedRows p legal inner outer f
  let m := a.count
  let n := g.jobs p legal Ω Z U
  have nm : n ≤ m := (g.actual p legal inner outer f).n_le
  have pos := (g.actual p legal inner outer f).hn
  have hm : 1 ≤ m := by change 2 ≤ n at pos; omega
  obtain ⟨_,emitted,comparisons⟩ := g.emitted p legal inner outer f
  have cells : a.emit.1.flatten.length = m*n := by
    change (g.selectedRows p legal inner outer f).emit.1.flatten.length = _
    rw [emitted,List.length_flatten]
    simp [List.map_map,Function.comp_def,m,n,a]
  change 2*a.emit.2 + m ≤ m^2 at comparisons
  have roster : a.roster.length = m := a.roster_length
  have bounding := Nat.mul_le_mul_left m nm
  have sq : m*m = m^2 := (pow_two _).symm
  have sm : m^2 ≤ m^10 := Nat.pow_le_pow_right hm (by decide)
  have prepCost : g.prep p legal outer ≤ 512*m^10 := g.prep_bound p legal inner outer f
  change g.prep p legal outer + 64*(a.roster.length + a.emit.2 + a.emit.1.flatten.length)
    ≤ 1024*m^10
  omega

theorem charge_length {a : ℕ} (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (prime : t+1 = Prime.row (F.input x v k).length + 2) :
    g.charge p legal inner outer f ≤
      ((F.input x v k).length+2)^(10 + 40*(exponent h z a+4)) := by
  have size := (g.selectedRows p legal inner outer f).machine_bound (g.count p legal seed iz ou)
  exact Prime.convert_charge size prime (g.charge_machines p legal inner outer f)
end
end SharpFlow.Advice.Eliminate.Compact
#print axioms SharpFlow.Advice.Eliminate.Compact.charge_length
