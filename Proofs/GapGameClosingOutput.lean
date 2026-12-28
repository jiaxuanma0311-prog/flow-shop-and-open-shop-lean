import GapGameClosingDriver
import JointOnly

namespace SharpFlow.Advice.Eliminate.Closing
open FlowShop.CurrentPaths Traversal
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
open FlowShop.Game.Projection (Bundle)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {a h z d L c : ℕ} {B H : ℝ} {C : Context a h z B H}

/-- The remaining information-theoretic input is just the grouping
    inequality. The coarse bound 100 is supplied by the traversal. -/
def context (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h)
    (ds : ∀ M : Bundle, M.game.RepetitionAt z)
    (graphs : GraphTheorem) (start : ℕ) (potential : ∀ i, start ≤ i+2 → PotentialAt i B) :
    Context a h z B 100 where
  large := ha
  ex := ex
  hz := hz
  decoder := decoder
  repeatBound := ds
  graphs := graphs
  start := max start (240*depth)
  point := by
    intro i hi R ready _ e he A ha g short k
    have small : g.c.β ≤ 1/4 := by
      have val : g.c.β = β := by unfold g;rw [ready.cfg]; rfl
      rw [val]
      norm_num [β]
    refine ⟨small,?_,ready.coarse_bound ((le_max_right _ _).trans hi) e he A k.val⟩
    exact potential i ((le_max_left _ _).trans hi) R ready e he A ha short k small

namespace Machine
variable (M : Machine)

def source (c : ℕ) : Sampling.Source alphabet where
  row := Prime.row
  slots := Prime.slots
  fits := Prime.fits
  shape i := shapeFor i (by decide : 2 ≤ 26)
  decision := M.decision c

theorem budget (c : ℕ) : (M.source c).Budget (M.exponent c+2) where
  slots r q h := (Prime.slot_budget r q h).trans (Nat.pow_le_pow_right (by omega) (by omega))
  decision q := (M.size q (q+(chosenShape q).bits) c).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

variable {M} {s : Selector C L d} {A : Algorithm} {j : Scale}

theorem Realizes.spec (run : M.Realizes c s A) (fit : Fits B H d)
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    (M.source c).direct.Spec := by
  constructor
  intro F x v k w ok
  obtain ⟨len,clean,good⟩ := ((M.source c).direct.valid_iff _ w).mp ok
  have clearTable : clear (F.input x v k).length w :=
    ((chosenShape (F.input x v k).length).check_complete w).mpr ⟨clean,good⟩
  obtain ⟨result,_,plan,real⟩ := run.plans F x v k w len clearTable
  exact (Bool.eq_iff_iff.mp real).trans ((plan.run fit.1 quality).reply.correct)

/-- The table selected by the two searches avoids *the specified*
    encoded bad-certificate formula, not an abstract verifier. -/
theorem extracted {M : Machine} {c : ℕ} (s : (M.source c).direct.Spec) (q : ℕ) :
    Admissible q ((M.source c).direct.findTable s (Prime.row q)) := by
  obtain ⟨len,clean,good⟩ := ((M.source c).direct.valid_iff _ _).mp
      ((M.source c).direct.findTable_valid s (Prime.row q))
  exact ⟨len,((chosenShape q).query_iff _ len).mpr ⟨clean,good⟩⟩

def Result (M : Machine) (c : ℕ) : Prop :=
  let D := (M.source c).direct
  ∃ spec : D.Spec,
    (∀ q, Admissible q (D.findTable spec (Prime.row q))) ∧
    (∀ F x v k, D.solve spec F x v k = true ↔
      ∃ w : Bits, w.length = k ∧ F.sat x (v++w) = true) ∧
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.totalCharge spec (Prime.row q))^k ≤ q) ∧
    ∃ K e : ℕ, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (Sampling.decideCNF D spec i j k = true ↔ Satisfiable i j k) ∧
      Sampling.cnfCharge D spec i j k ≤ K * (m+n+1)^e

theorem Realizes.result (run : M.Realizes c s A) (fit : Fits B H d)
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    M.Result c := by
  have spec := run.spec fit quality
  obtain ⟨p,hp⟩ := (M.source c).inputs (M.budget c)
  have b := (M.source c).direct.bounds hp
  obtain ⟨r,row⟩ := b.row
  obtain ⟨K,cnf⟩ := Sampling.cnf_poly spec b.budget row
  exact ⟨spec,extracted spec,(M.source c).direct.solve_iff spec,b.subpower spec,
      K,2*degree (Sampling.Direct.exponent alphabet p)+2,cnf⟩

#print axioms Realizes.result
end Machine
end
end SharpFlow.Advice.Eliminate.Closing
