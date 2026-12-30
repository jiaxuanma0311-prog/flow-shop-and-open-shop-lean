import EliminateFull

namespace SharpFlow.Advice
namespace Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

set_option synthInstance.maxSize 1600

inductive Scale where
  | machines
  | lengths
  | variation

def Scale.eval (m n : ℕ) (matrix : Grid) : Scale → ℕ
  | .machines => Nat.log 2 m
  | .lengths => height matrix m n
  | .variation => Nat.log 2 (SharpFlow.variation matrix m n + 2)

theorem Scale.mem (j : Scale) (m n : ℕ) (matrix : Grid) :
    Scale.eval m n matrix j ∈ ({height matrix m n,
      Nat.log 2 (SharpFlow.variation matrix m n + 2), Nat.log 2 m} : Finset ℕ) := by
  cases j <;> simp [Scale.eval]

structure Algorithm where
  start : ℕ → ℕ → Grid → ℕ → ℕ → ℝ
  time : ℕ → ℕ → Grid → ℝ

/-- One algorithm and one approximation denominator for all inputs.
This states the approximation hypothesis only for restricted matrices. -/
def Guarantees (A : Algorithm) (j : Scale) (L num den : ℕ) :=
  ∀ (m n : ℕ) (r : Grid), 2 ≤ n → n ≤ m →
    L ≤ Scale.eval m n r j →
    (∀ i, i < m → (∃! k, k < n ∧ 1 < r i k) ∧
      ∀ k, k < n → 1 ≤ r i k ∧ r i k ≤ (m^2+1)*m+1) →
    RealTimes.Rectangular r (A.start m n r) m n (A.time m n r) ∧
    ∀ y T, RealTimes.Rectangular r y m n T →
      (den:ℝ) * A.time m n r ≤ ((num * (Scale.eval m n r j + 1):ℕ):ℝ) * T

def denominator (h z a d : ℕ) := 5*(Compact.exponent h z a+4+2)*(4*d*512^2)

theorem positive_denominator (h z a d : ℕ) (hd : 0 < d) : 0 < denominator h z a d := by
  unfold denominator
  positivity

/-- What the supplied interpreter must compute on good advice:
brute force for short queries, a rejected game with no legal labeling,
or the threshold comparison on the generated matrix. -/
inductive Produced (A : Algorithm) (cutoff L b h z a u d : ℕ)
    (F : Formula) (x v : Bits) (k : ℕ) : Bool → Prop where
  | short (small : (F.input x v k).length ≤ cutoff) :
      Produced A cutoff L b h z a u d F x v k ((allBits k).any (fun w => F.sat x (v++w)))
  | illegal {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t b h z)
      (bad : ¬ ∀ y, ∃ l, g.M.game.valid y l) :
      Produced A cutoff L b h z a u d F x v k false
  | computed {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t b h z)
      (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
      {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
      [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
      [DecidableEq (Fin (4*z) → g.M.Y)]
      (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
      (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
      (f : Tests.Family (t+1) Ω)
      (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
      (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
      (ispec : Spectral inner) (ospec : ∀ y, Spectral (outer y))
      (large : 512 ≤ t+1) (threshold : L ≤ t+1)
      (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) u d f.size (t+1)) :
      Produced A cutoff L b h z a u d F x v k
        (let m := g.machines p legal inner outer f
         let n := g.jobs p legal Ω Z U
         let r := g.matrix p legal inner outer f
         decide ((4*d*512^2)*⌊A.time m n r⌋₊ ≤ u*(t+1)^3*volume m n (t+1)))

set_option maxHeartbeats 2500000 in
theorem Produced.execution {A : Algorithm} {cutoff L b h z a u d k : ℕ}
    {F : Formula} {x v : Bits} {result : Bool} {j : Scale}
    (r : Produced A cutoff L b h z a u d F x v k result)
    (hu : 0 < u) (ratio : u ≤ d)
    (quality : Guarantees A j L u (denominator h z a d)) :
    Execution cutoff F x v k result := by
  cases r with
  | short h => exact .small h
  | illegal g bad => exact g.illegal bad
  | computed g p legal inner outer f seed iz ou ispec ospec big large bound =>
    let G := g.game
    let B := g.enc p legal
    let R := reduction G B (maps G B) inner outer f
    have upper := (selected G B (maps G B) inner outer f).machine_bound
      (g.count p legal seed iz ou)
    have par := (fun {m n P : ℕ} (R : Routes m n P) => Scale.mem j m n R.matrix) R
    have minScale := (R.common_scale upper _ par).1
    obtain ⟨run,approx⟩ := quality _ _ R.matrix R.hn R.n_le (large.trans minScale)
      (fun i hi => ⟨(R.restricted i hi).1,fun k _ => (R.restricted i hi).2 k⟩)
    exact g.answer p legal inner outer f seed iz ou ispec ospec big hu ratio bound par run approx

/-- These premises concern the source-table test and the execution
of the supplied advised program, before invoking any optimality bound. -/
structure ReductionProgram (D : Advised) (A : Algorithm)
    (cutoff L b h z a u d : ℕ) : Prop where
  good : ∀ i, ∃ t, D.valid i t
  program : ∀ (F : Formula) (x v : Bits) (k : ℕ) (t : Bits),
    D.valid (D.row (F.input x v k).length) t →
    Produced A cutoff L b h z a u d F x v k (Program.run [] (F.input x v k ++ t)
      (D.decision (F.input x v k).length))

theorem ReductionProgram.pipeline {D : Advised} {A : Algorithm}
    {cutoff L b h z a u d : ℕ} {j : Scale}
    (R : ReductionProgram D A cutoff L b h z a u d)
    (hu : 0 < u) (ratio : u ≤ d) (quality : Guarantees A j L u (denominator h z a d)) :
    Pipeline D cutoff :=
  ⟨R.good,fun F x v k t g => (R.program F x v k t g).execution hu ratio quality⟩

/-- The gate and bit counts here are conditional on the specified
program realization.  They do not assert uniform generation of that
program, the spectral graphs, or the sampling-table verifier. -/
theorem from_approximation {D : Advised} {A : Algorithm}
    {cutoff L b h z a u d c : ℕ} {j : Scale}
    (R : ReductionProgram D A cutoff L b h z a u d)
    (hu : 0 < u) (ratio : u ≤ d) (quality : Guarantees A j L u (denominator h z a d))
    (B : SourceBounds D c) :
    let s := (R.pipeline hu ratio quality).implements.spec
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.totalCharge s (D.row q))^k ≤ q) ∧
    ∃ C, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (decideCNF D s i j k = true ↔ Satisfiable i j k) ∧
      cnfCharge D s i j k ≤ C * (m+n+1)^(2*degree c+2) :=
  source_cnf (R.pipeline hu ratio quality) B

end Eliminate
end SharpFlow.Advice

