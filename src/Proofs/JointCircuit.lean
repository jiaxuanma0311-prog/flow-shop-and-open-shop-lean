import JointUniform
import EliminateDirectTrace
import GapGameTerminal
namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game.Projection Traversal
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
noncomputable section
variable {a h z c d L : ℕ} {B H : ℝ}

def Sources.boolean (ha : 10 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (init : ∀ (F : Formula) (x v : Bits) (k l : ℕ), (F.input x v k).length ≤ l →
      Bundle.HasNet a (Bundle.base (predicate F x v k)) l)
    (step : Bundle.LocalConstruction (Bundle.HasNet a) a h)
    (ds : ∀ M : Bundle, M.game.RepetitionAt z) (graphs : GraphTheorem)
    (start : ℕ) (bounds : ∀ i, start ≤ i+2 → LocalBounds i B H) : Sources a h z B H where
  ha := ha
  ex := ex
  hz := hz
  Inv := Bundle.HasNet a
  init := init
  step := step
  finish := fun _ _ _ => Bundle.finish_net
  ds := ds
  graphs := graphs
  start := start
  localBounds := bounds

namespace Sources
variable (s : Sources a h z B H) (fit : Fits B H d)
def query (L : ℕ) (F : Formula) (x v : Bits) (k : ℕ) (w : Bits)
    (ok : clear (F.input x v k).length w) :=
  Classical.choose (s.test (L:=L) fit F x v k w ok)

structure Gates (A : Algorithm) (L c : ℕ) where
  body : ℕ → Net Port
  decision : ℕ → Net Port
  compare : ∀ i, (shapeFor i (by decide : 2 ≤ 26)).Core (body i)
  body_cost : ∀ i, (body i).size ≤ (i+2)^c
  decision_cost : ∀ q, (decision q).size ≤ (q+2)^c
  realize : ∀ (F : Formula) (x v : Bits) (k : ℕ) (w : Bits),
    w.length = (chosenShape (F.input x v k).length).bits →
    ∀ ok : clear (F.input x v k).length w,
    (decision (F.input x v k).length).run (read [] (F.input x v k ++ w)) =
      s.query fit L F x v k w ok A

namespace Gates
variable {s : Sources a h z B H} {fit : Fits B H d} {A : Algorithm} (g : Gates s fit A L c)
def net : Sampling.Direct alphabet where
  row := Prime.row
  slots := Prime.slots
  fits := Prime.fits
  shape := fun i => shapeFor i (by decide : 2 ≤ 26)
  body := g.body
  decision := g.decision
  core := g.compare

theorem sizes : g.net.Inputs (c+2) := by
  refine ⟨?_,?_,?_⟩
  · intro r q hq
    exact (Prime.slot_budget r q hq).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact fun i => (g.body_cost i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact fun i => (g.decision_cost i).trans (Nat.pow_le_pow_right (by omega) (by omega))

variable {j : Scale}
theorem agrees (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    g.net.Spec := by
  constructor
  intro F x v k w valid
  obtain ⟨len,clean,good⟩ := (g.net.valid_iff _ _).mp valid
  have ok : clear (F.input x v k).length w :=
    ((chosenShape (F.input x v k).length).check_complete w).mpr ⟨clean,good⟩
  have emit := Classical.choose_spec (s.test (L:=L) fit F x v k w ok) A
  rw [show (g.net.decision (F.input x v k).length).run (read [] (F.input x v k ++ w)) = _
    from g.realize F x v k w len ok]
  exact decides emit fit quality

/-- Conditional circuit accounting. No cost of uniform generation
of the source circuits is included in these gate counts. -/
theorem counted_cnf (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    let r := g.net
    let y := g.agrees quality
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (r.totalCharge y (r.row q))^k ≤ q) ∧
    ∃ G, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (Sampling.decideCNF r y i j k = true ↔ Satisfiable i j k) ∧
      Sampling.cnfCharge r y i j k ≤
        G * (m+n+1)^(2*degree (Sampling.Direct.exponent alphabet (c+2))+2) := by
  obtain ⟨r,row⟩ := (g.net.bounds g.sizes).row
  exact ⟨(g.net.bounds g.sizes).subpower _,Sampling.cnf_poly _ (g.net.bounds g.sizes).budget row⟩
end Gates
end Sources
end
end SharpFlow.Advice.Eliminate
