import EliminateChecker

namespace SharpFlow.Advice
namespace Eliminate
namespace Sampling
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

/-- The program can treat malformed tables as immediate failures
and malformed certificates as non-evidence.  Only its agreement with
the finite list computation is required. -/
structure Compilation (D : Advised) (α c : ℕ) where
  shape : ∀ i, Shape i α
  width : ∀ i, D.width i = (shape i).bits
  cert : ∀ i, D.cert i = (shape i).proofBits
  compute : ∀ i (x w : Bits), x.length = D.width i → w.length = D.cert i →
    Program.run x w (D.verifier i) = (shape i).check x w
  slots : ∀ r q, q ≤ 2^r → D.slots q ≤ (r+2)^c
  validation : ∀ i, Program.cost (D.verifier i) ≤ (i+2)^c
  decision : ∀ q, Program.cost (D.decision q) ≤ (q+2)^c

namespace Compilation
variable {D : Advised} {α c : ℕ} (T : Compilation D α c)

theorem accepted (i : ℕ) (x : Bits) :
    D.valid i x ↔ x.length = D.width i ∧
      (T.shape i).clean x = true ∧ (T.shape i).goodTable x := by
  unfold Advised.valid
  apply and_congr_right
  intro len
  rw [← Shape.check_complete]
  apply not_congr
  apply exists_congr
  intro w
  rw [← T.cert]
  apply and_congr_right
  intro hw
  rw [T.compute i x w len hw]

include T in
theorem advice (i : ℕ) : ∃ x, D.valid i x := by
  obtain ⟨x,l,ok⟩ := (T.shape i).encoded_good
  exact ⟨x,(T.accepted _ _).mpr ⟨l.trans (T.width i).symm,ok⟩⟩

include T in
theorem bound : SourceBounds D (Interface.exp α c) := by
  have lo : c ≤ Interface.exp α c := by unfold Interface.exp;omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun r q h => (T.slots _ _ h).trans (Nat.pow_le_pow_right (by omega) lo)
  · intro i
    rw [T.width]
    exact (T.shape i).lengths.1.trans
      (Nat.pow_le_pow_right (by omega) (by unfold Interface.exp;omega))
  · intro i
    rw [T.cert]
    exact (T.shape i).lengths.2.trans
      (Nat.pow_le_pow_right (by omega) (by unfold Interface.exp;omega))
  · exact fun i => (T.validation i).trans (Nat.pow_le_pow_right (by omega) lo)
  · exact fun q => (T.decision q).trans (Nat.pow_le_pow_right (by omega) lo)

/-- The decision-program contract only needs inputs represented by
actual tables. It need not handle malformed strings. -/
def Runs (A : Algorithm) (cutoff L b h z C u d : ℕ) : Prop :=
  ∀ (F : Formula) (x v : Bits) (k : ℕ),
    let q := (F.input x v k).length
    let i := D.row q
    ∀ f : (T.shape i).Addr → (T.shape i).A, (T.shape i).goodTable (encodeMap f) →
    Generated A cutoff L b h z C α u d F x v k
      (Program.run [] (F.input x v k ++ encodeMap f) (D.decision q))

variable {A : Algorithm} {cutoff L b h z C u d : ℕ}

def reduction (H : T.Runs A cutoff L b h z C u d)
    (hu : 0 < u) (ratio : 6*u ≤ d) :
    ReductionProgram D A cutoff L b h z (seedFactor C α) u d where
  good := T.advice
  program := by
    intro F x v k t vt
    let i := D.row (F.input x v k).length
    obtain ⟨_,clean,good⟩ := (T.accepted i t).mp vt
    have ht : encodeMap (parse t : (T.shape i).Addr → (T.shape i).A) = t := beq_iff_eq.mp clean
    have exec := H F x v k (parse t) (by rw [ht]; exact good)
    rw [ht] at exec
    exact exec.produced hu ratio

theorem from_checker {j : Scale}
    (H : T.Runs A cutoff L b h z C u d)
    (hu : 0 < u) (ratio : 6*u ≤ d)
    (quality : Guarantees A j L u (denominator h z (seedFactor C α) d)) :
    let R := T.reduction H hu ratio
    let s := (R.pipeline hu (by omega) quality).implements.spec
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.totalCharge s (D.row q))^k ≤ q) ∧
    ∃ B, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (decideCNF D s i j k = true ↔ Satisfiable i j k) ∧
      cnfCharge D s i j k ≤ B * (m+n+1)^(2*degree (Interface.exp α c)+2) :=
  from_approximation (T.reduction H hu ratio) hu (by omega) quality T.bound
end Compilation
end Sampling

end Eliminate
end SharpFlow.Advice

