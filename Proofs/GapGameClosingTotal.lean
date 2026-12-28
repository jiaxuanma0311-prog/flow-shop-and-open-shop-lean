import GapGameClosingOutput
namespace SharpFlow.Advice.Eliminate.Closing
open Traversal
open FlowShop.Game.Projection (Bundle)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def factor (h z d : ℕ) := denominator h z (seedFactor depth alphabet) d

/-- The per-length statement has no computational implementation
    premise. For the elimination across lengths, only the integers
    computed by a fixed local machine are required. -/
def Outcome {a h z : ℕ} {B H : ℝ} (C : Context a h z B H) (d : ℕ) : Prop :=
  0 < factor h z d ∧
  (∃ t : ℕ, ∀ i, let S := shapeFor i (by decide : 2 ≤ 26)
    S.badFormula.code.length + S.bits + S.proofBits + S.verifierNet.size ≤ (i+2)^t) ∧
  ∀ L : ℕ, Nonempty (Selector C L d) ∧
    (∀ q : ℕ, ∃ w : Bits, Admissible q w) ∧
    ∀ s : Selector C L d,
      (∀ r : Request, (s.call r).scalar ≤ (s.call r).charge ∧
        (s.call r).charge ≤ (r.q+2)^MatrixPlan.degree h z) ∧
      ∀ (A : Algorithm) (j : Scale), Guarantees A j L 1 (factor h z d) →
        (∀ r : Request, (s.call r).reply d A = true ↔
           ∃ u : Bits, u.length = r.k ∧ r.F.sat r.x (r.v++u) = true) ∧
        ∀ (M : Machine) (c : ℕ), M.Realizes c s A → M.Result c

theorem Context.close {a h z : ℕ} {B H : ℝ} (C : Context a h z B H) :
    ∃ d : ℕ, Outcome C d := by
  obtain ⟨d,fit⟩ := denominator_exists B H
  have hd : 6 ≤ d := fit.1
  obtain ⟨t,ht⟩ := Sampling.Shape.query_poly alphabet
  refine ⟨d,positive_denominator _ _ _ _ (by omega),⟨t,fun i => ht i _⟩,?_⟩
  intro L
  refine ⟨C.selector L fit,?_,?_⟩
  · intro q
    obtain ⟨w,len,ok⟩ := one_table q
    exact ⟨w,(admit_iff _ _).mpr ⟨len,ok⟩⟩
  intro s
  refine ⟨s.bill,?_⟩
  intro A j quality
  refine ⟨fun r => (((s.checked r).1.run hd quality).reply).correct,?_⟩
  exact fun _ _ sim => sim.result fit quality

/-- Entry point for the current conditional reduction. The decoder
    and graph hypotheses are local external inputs. The remaining
    traversal hypothesis has only the fine-scale grouping inequality.
    The conclusion separates arithmetic charged on one matrix from
    the additional requirement of a polynomial-time implementation. -/
theorem reduction {a h z : ℕ} {B : ℝ}
    (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h)
    (ds : ∀ M : Bundle, M.game.RepetitionAt z) (graphs : GraphTheorem)
    (start : ℕ) (potential : ∀ i, start ≤ i+2 → PotentialAt i B) :
    ∃ d : ℕ, Outcome (context ha ex hz decoder ds graphs start potential) d :=
  (context ha ex hz decoder ds graphs start potential).close

#print axioms reduction
end
end SharpFlow.Advice.Eliminate.Closing
