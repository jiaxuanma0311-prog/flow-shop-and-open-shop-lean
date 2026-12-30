import EliminateTable
import SeedExistLength

namespace SharpFlow.Advice
namespace Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

set_option synthInstance.maxSize 1600

def seedFactor (C α : ℕ) := 1 + 2*C + 2*(C+1)*(α+1000)

open FlowShop.CurrentPaths.Seed.Existence (branchBits branch_linear)
theorem seed_size {P C α : ℕ} {Ω : Type} [Fintype Ω]
    (large : 2 ≤ P) (address : Ω ↪ (Fin (branchBits P C α) → Bool)) :
    Fintype.card Ω ≤ 2^(seedFactor C α * P) := by
  have h := Fintype.card_le_of_injective _ address.injective
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (branch_linear P C α large))

/-- The traversal data and the entropy control required by Lemma 3
come before the scheduling reduction.  No timing fact is assumed. -/
inductive Generated (A : Algorithm) (cutoff L b h z C α u d : ℕ)
    (F : Formula) (x v : Bits) (k : ℕ) : Bool → Prop where
  | short (small : (F.input x v k).length ≤ cutoff) :
      Generated A cutoff L b h z C α u d F x v k ((allBits k).any (fun w => F.sat x (v++w)))
  | illegal {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t b h z)
      (bad : ¬ ∀ y, ∃ l, g.M.game.valid y l) :
      Generated A cutoff L b h z C α u d F x v k false
  | computed {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t b h z)
      (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
      {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
      [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
      [DecidableEq (Fin (4*z) → g.M.Y)]
      (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
      (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
      (f : Tests.Family (t+1) Ω)
      (seed : Ω ↪ (Fin (branchBits (t+1) C α) → Bool))
      (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
      (ispec : Spectral inner) (ospec : ∀ y, Spectral (outer y))
      (large : 512 ≤ t+1) (threshold : L ≤ t+1)
      (data : FamilyData f u d) :
      Generated A cutoff L b h z C α u d F x v k
        (let m := g.machines p legal inner outer f
         let n := g.jobs p legal Ω Z U
         let r := g.matrix p legal inner outer f
         decide ((4*d*512^2)*⌊A.time m n r⌋₊ ≤ u*(t+1)^3*volume m n (t+1)))


theorem Generated.produced {A : Algorithm} {cutoff L b h z C α u d k : ℕ}
    {F : Formula} {x v : Bits} {result : Bool}
    (run : Generated A cutoff L b h z C α u d F x v k result)
    (hu : 0 < u) (ratio : 6*u ≤ d) :
    Produced A cutoff L b h z (seedFactor C α) u d F x v k result := by
  cases run with
  | short h => exact .short h
  | illegal g bad => exact .illegal g bad
  | computed g p legal inner outer f seed iz ou ispec ospec big large data =>
    exact .computed g p legal inner outer f (seed_size (by omega) seed) iz ou ispec ospec big large (data.path hu ratio)

namespace Sampling
open FlowShop.CurrentPaths.Seed.Existence
open scoped Classical

/-- The verifier only has to implement the integer count comparison.
Both its advice and certificate are arrays with a proved bit layout. -/
structure Interface (D : Advised) (α c : ℕ) where
  shape : ∀ i, Shape i α
  width : ∀ i, D.width i = (shape i).bits
  cert : ∀ i, D.cert i = (shape i).proofBits
  verify : ∀ i x w, x.length = D.width i → w.length = D.cert i →
    (Program.run x w (D.verifier i) = true ↔
      rejects ((shape i).table x) (i+2) ((shape i).witness w))
  slots : ∀ r q, q ≤ 2^r → D.slots q ≤ (r+2)^c
  validation : ∀ i, Program.cost (D.verifier i) ≤ (i+2)^c
  decision : ∀ q, Program.cost (D.decision q) ≤ (q+2)^c

namespace Interface
variable {D : Advised} {α c : ℕ} (T : Interface D α c)

theorem valid_iff (i : ℕ) (x : Bits) :
    D.valid i x ↔ x.length = D.width i ∧ (T.shape i).goodTable x := by
  unfold Advised.valid
  apply and_congr_right
  intro len
  rw [← not_iff_not]
  simp only [not_not,Shape.bad_iff]
  constructor
  · rintro ⟨w,hw,hit⟩
    exact ⟨w,hw.trans (T.cert i),(T.verify _ _ _ len hw).mp hit⟩
  · rintro ⟨w,hw,hit⟩
    have eq := hw.trans (T.cert i).symm
    exact ⟨w,eq,(T.verify _ _ _ len eq).mpr hit⟩

include T in
theorem have_table (i : ℕ) : ∃ x : Bits, D.valid i x := by
  obtain ⟨x,hx,good⟩ := (T.shape i).exists_good
  exact ⟨x,(T.valid_iff i x).mpr ⟨hx.trans (T.width i).symm,good⟩⟩

def exp (α c : ℕ) := c + 2*α + 1004

include T in
theorem source : SourceBounds D (exp α c) := by
  have lo : c ≤ exp α c := by unfold exp;omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun r q h => (T.slots _ _ h).trans (Nat.pow_le_pow_right (by omega) lo)
  · intro i
    rw [T.width]
    exact (T.shape i).lengths.1.trans
      (Nat.pow_le_pow_right (by omega) (by unfold exp;omega))
  · intro i
    rw [T.cert]
    exact (T.shape i).lengths.2.trans
      (Nat.pow_le_pow_right (by omega) (by unfold exp;omega))
  · exact fun i => (T.validation i).trans (Nat.pow_le_pow_right (by omega) lo)
  · exact fun q => (T.decision q).trans (Nat.pow_le_pow_right (by omega) lo)

/-- The program condition is required only on actual sampling tables
passing the branching-program test.  In particular, existence of a
good string is no longer part of the interface. -/
def Runs (A : Algorithm) (cutoff L b h z C u d : ℕ) : Prop :=
  ∀ (F : Formula) (x v : Bits) (k : ℕ) (t : Bits),
    let q := (F.input x v k).length
    let i := D.row q
    t.length = (T.shape i).bits → (T.shape i).goodTable t →
    Generated A cutoff L b h z C α u d F x v k
      (Program.run [] (F.input x v k ++ t) (D.decision q))

variable {A : Algorithm} {cutoff L b h z C u d : ℕ}

def reduce (H : T.Runs A cutoff L b h z C u d)
    (hu : 0 < u) (ratio : 6*u ≤ d) :
    ReductionProgram D A cutoff L b h z (seedFactor C α) u d where
  good := T.have_table
  program := by
    intro F x v k t vt
    obtain ⟨ht,good⟩ := (T.valid_iff _ _).mp vt
    exact (H F x v k t (ht.trans (T.width _)) good).produced hu ratio

theorem joint_to_cnf {j : Scale}
    (H : T.Runs A cutoff L b h z C u d)
    (hu : 0 < u) (ratio : 6*u ≤ d)
    (quality : Guarantees A j L u (denominator h z (seedFactor C α) d)) :
    let R := T.reduce H hu ratio
    let s := (R.pipeline hu (by omega) quality).implements.spec
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.totalCharge s (D.row q))^k ≤ q) ∧
    ∃ B, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (decideCNF D s i j k = true ↔ Satisfiable i j k) ∧
      cnfCharge D s i j k ≤ B * (m+n+1)^(2*degree (exp α c)+2) :=
  from_approximation (T.reduce H hu ratio) hu (by omega) quality T.source

end Interface
end Sampling

end Eliminate
end SharpFlow.Advice

