import EliminateCalls

namespace SharpFlow.Advice
namespace Eliminate
namespace Sampling
open FlowShop FlowShop.Game SharpFlow.Tests
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
set_option synthInstance.maxSize 1700

/-- The table, traversal and field in the matrix construction all use
the same prime i+2.  The large branch specifies raw list traversals,
program masks and permutations, not a path bound or a mean length. -/
inductive Trace (A : Algorithm) (cutoff L b h z C α u d : ℕ)
    (F : Formula) (x v : Bits) (k i : ℕ) (S : Shape i α) (w : Bits) : Bool → Prop where
  | short (small : (F.input x v k).length ≤ cutoff) :
      Trace A cutoff L b h z C α u d F x v k i S w
        ((allBits k).any (fun a => F.sat x (v++a)))
  | illegal [Fact (i+2).Prime] (g : Compact F x v k (i+1) b h z)
      (bad : ¬ ∀ y, ∃ l, g.M.game.valid y l) :
      Trace A cutoff L b h z C α u d F x v k i S w false
  | computed [Fact (i+2).Prime] (g : Compact F x v k (i+1) b h z)
      (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
      {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
      [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
      [DecidableEq (Fin (4*z) → g.M.Y)]
      (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
      (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
      {J : ℕ} (R : Traversal.Raw (i+2) J Ω)
      (ki : Fintype.card R.I ≤ 2^(i+2).log2)
      (ui : Fintype.card R.U ≤ 2^(Traversal.Raw.rest (i+2) C α))
      (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
      (ispec : Spectral inner) (ospec : ∀ y, Spectral (outer y))
      (large : 512 ≤ i+2) (threshold : L ≤ i+2)
      (data : S.Evidence w R u d) :
      Trace A cutoff L b h z C α u d F x v k i S w
        (let m := g.machines p legal inner outer R.family
         let n := g.jobs p legal Ω Z U
         let r := g.matrix p legal inner outer R.family
         decide ((4*d*512^2)*⌊A.time m n r⌋₊ ≤ u*(i+2)^3*volume m n (i+2)))

theorem Trace.produced {A : Algorithm} {cutoff L b h z C α u d i k : ℕ}
    {F : Formula} {x v w : Bits} {result : Bool} {S : Shape i α}
    (run : Trace A cutoff L b h z C α u d F x v k i S w result)
    (ok : S.goodTable w) :
    Generated A cutoff L b h z C α u d F x v k result := by
  cases run with
  | short h => exact .short h
  | illegal g bad => exact .illegal g bad
  | computed g p legal inner outer R ki ui iz ou ispec ospec big large data =>
    exact Generated.of_raw g p legal inner outer R ki ui iz ou ispec ospec big large
      (S.estimates w R ok data)

namespace Compilation
variable {D : Advised} {α c : ℕ} (T : Compilation D α c)
variable {A : Algorithm} {cutoff L b h z C u d : ℕ}

def Execution (A : Algorithm) (cutoff L b h z C u d : ℕ) : Prop :=
  ∀ (F : Formula) (x v : Bits) (k : ℕ),
    let q := (F.input x v k).length
    let i := D.row q
    ∀ f : (T.shape i).Addr → (T.shape i).A, (T.shape i).goodTable (encodeMap f) →
    Trace A cutoff L b h z C α u d F x v k i (T.shape i) (encodeMap f)
      (Program.run [] (F.input x v k ++ encodeMap f) (D.decision q))

theorem query (H : T.Execution A cutoff L b h z C u d) :
    T.Runs A cutoff L b h z C u d :=
  fun F x v k f good => (H F x v k f good).produced good

theorem traversal_to_cnf {j : Scale}
    (H : T.Execution A cutoff L b h z C u d)
    (hu : 0 < u) (ratio : 6*u ≤ d)
    (quality : Guarantees A j L u (denominator h z (seedFactor C α) d)) :
    let R := T.reduction (T.query H) hu ratio
    let s := (R.pipeline hu (by omega) quality).implements.spec
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.totalCharge s (D.row q))^k ≤ q) ∧
    ∃ B, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (decideCNF D s i j k = true ↔ Satisfiable i j k) ∧
      cnfCharge D s i j k ≤ B * (m+n+1)^(2*degree (Interface.exp α c)+2) :=
  T.from_checker (T.query H) hu ratio quality

end Compilation
end Sampling

end Eliminate
end SharpFlow.Advice

