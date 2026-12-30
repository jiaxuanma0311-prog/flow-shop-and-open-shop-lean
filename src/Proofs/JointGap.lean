import JointImplementation
namespace SharpFlow.Advice.Eliminate.Closing.FromSAT
open FlowShop FlowShop.Game.Projection.Bundle.Apply Traversal Literature
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

def Gap (p : Parameters) (a z d : ℕ) :=
  0 < Den p a z d ∧
  (∀ q : ℕ, ∃ w : Bits, Admissible q w) ∧
  (∀ L : ℕ, ∀ r : Request, ∃ c : Call,
    CorrectCall p a z d L r c ∧ c.scalar ≤ c.charge ∧
    c.charge ≤ (r.q+2)^MatrixPlan.degree (overhead a p.A) z ∧
    ∀ (A : Algorithm) (j : Scale), Guarantees A j L 1 (Den p a z d) →
      (c.reply d A = true ↔ ∃ w : Bits, w.length = r.k ∧ r.F.sat r.x (r.v++w) = true)) ∧
  ∀ (A : Algorithm), Feasible A → ∀ (j : Scale) (N : ℕ),
    Counterexample A j N (1/(Den p a z d:ℝ)) ∨
    ∀ {K : Type} [Fintype K] (R : Track.Rule K) (e : ℕ),
      Runs p a z d (2*N) A R e → R.compile.Result (Track.Rule.exponent K e)

theorem gap {p : Parameters} (graphs : FHYGraph) (ds : DS14) (input : Available p) :
    ∃ a z d, p.Fits a ∧ z = 1024*a ∧ Fits 501 100 d ∧ Gap p a z d := by
  obtain ⟨a,ok⟩ := p.choose
  let z := 1024*a
  obtain ⟨d,fit⟩ := denominator_exists 501 100
  have six := fit.1
  have dp : 0 < Den p a z d := positive_denominator _ _ _ _ (by omega)
  refine ⟨a,z,d,ok,rfl,fit,dp,?_,?_,?_⟩
  · intro q
    obtain ⟨w,len,clear⟩ := one_table q
    exact ⟨w,(admit_iff q w).mpr ⟨len,clear⟩⟩
  · intro L r
    obtain ⟨c,h⟩ := construct graphs ds input ok (le_refl z) fit L r
    exact ⟨c,h,h.2.1,h.1.bound,fun _ _ good => (consequence fit good h).2.2⟩
  intro A feasible j N
  by_cases good : Guarantees A j (2*N) 1 (Den p a z d)
  · exact Or.inr (fun _ _ sim => finish (decision fit good sim))
  exact Or.inl (bad_input feasible dp good)

end
end SharpFlow.Advice.Eliminate.Closing.FromSAT
