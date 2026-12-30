import EliminateDirectCost
import EliminateTrace

namespace SharpFlow.Advice.Eliminate.Sampling
noncomputable section
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

namespace Direct
variable {α c : ℕ} (D : Direct α)
variable {A : Algorithm} {cutoff L b h z C u d : ℕ}

/-- The length-indexed decision circuit sees both the input and the
selected table on permanent input wires. The only large-instance
contract concerns the matrix threshold on *encoded* good tables. -/
def Execution (A : Algorithm) (cutoff L b h z C u d : ℕ) : Prop :=
  ∀ (F : Formula) (x v : Bits) (k : ℕ),
    let q := (F.input x v k).length
    let i := D.row q
    ∀ f : (D.shape i).Addr → (D.shape i).A, (D.shape i).goodTable (encodeMap f) →
    Trace A cutoff L b h z C α u d F x v k i (D.shape i) (encodeMap f)
      ((D.decision q).run (read [] (F.input x v k ++ encodeMap f)))

theorem spec {j : Scale} (H : D.Execution A cutoff L b h z C u d)
    (hu : 0 < u) (ratio : 6*u ≤ d)
    (quality : Guarantees A j L u (denominator h z (seedFactor C α) d)) : D.Spec := by
  constructor
  intro F x v k w hw
  let i := D.row (F.input x v k).length
  obtain ⟨_,clean,good⟩ := (D.valid_iff i w).mp hw
  have ht : encodeMap (parse w : (D.shape i).Addr → (D.shape i).A) = w := beq_iff_eq.mp clean
  have run := H F x v k (parse w) (by rw [ht]; exact good)
  rw [ht] at run
  exact (((run.produced good).produced hu ratio).execution hu (by omega) quality).reply.correct

/-- Only the inner comparison and the advised decision need a supplied
gate count. The two encoding checks are charged by guard_size. -/
structure Inputs (c : ℕ) : Prop where
  slots : ∀ r q, q ≤ 2^r → D.slots q ≤ (r+2)^c
  body : ∀ i, (D.body i).size ≤ (i+2)^c
  decision : ∀ q, (D.decision q).size ≤ (q+2)^c

def exponent (α c : ℕ) := (c+2*α+1004)*2+7

theorem bounds (B : D.Inputs c) : SourceBounds D (exponent α c) := by
  have hc : c ≤ exponent α c := by unfold exponent;omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun r q h => (B.slots _ _ h).trans (Nat.pow_le_pow_right (by omega) hc)
  · exact fun i => (D.shape i).lengths.1.trans
      (Nat.pow_le_pow_right (by omega) (by unfold exponent;omega))
  · exact fun i => (D.shape i).lengths.2.trans
      (Nat.pow_le_pow_right (by omega) (by unfold exponent;omega))
  · intro i
    let K := (i+2)^(c+2*α+1004)
    have k : 1 ≤ K := Nat.pow_pos (by omega)
    have k' : K ≤ K^2 := by nlinarith
    have t : (D.body i).size ≤ K := (B.body i).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have x : ((D.shape i).bits+1)^2 ≤ (2*K)^2 := by
      have z : (D.shape i).bits ≤ K := (D.shape i).lengths.1.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.pow_le_pow_left (by omega) 2
    have w : ((D.shape i).proofBits+1)^2 ≤ (2*K)^2 := by
      have z : (D.shape i).proofBits ≤ K := (D.shape i).lengths.2.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.pow_le_pow_left (by omega) 2
    rw [Nat.mul_pow] at x w
    apply ((D.shape i).guard_size _).trans
    rw [exponent,pow_add,pow_mul]
    exact le_trans (show _ ≤ K^2 * 2^7 by omega)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7))
  · exact fun q => (B.decision q).trans (Nat.pow_le_pow_right (by omega) hc)

/-- This result counts actual NAND gates and encoded input bits.
It does not assume that mutable registers can reread their inputs,
nor does it prove uniform generation of the two source circuits. -/
theorem traversal_to_cnf {j : Scale}
    (H : D.Execution A cutoff L b h z C u d) (B : D.Inputs c)
    (hu : 0 < u) (ratio : 6*u ≤ d)
    (quality : Guarantees A j L u (denominator h z (seedFactor C α) d)) :
    let s := D.spec H hu ratio quality
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.totalCharge s (D.row q))^k ≤ q) ∧
    ∃ B, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (decideCNF D s i j k = true ↔ Satisfiable i j k) ∧
      cnfCharge D s i j k ≤ B * (m+n+1)^(2*degree (exponent α c)+2) := by
  obtain ⟨r,row⟩ := (D.bounds B).row
  exact ⟨(D.bounds B).subpower _,cnf_poly _ (D.bounds B).budget row⟩

end Direct
end
end SharpFlow.Advice.Eliminate.Sampling

