import JointChoice
import GapGameTrackOutput
namespace SharpFlow.Advice.Eliminate.Closing.FromSAT
open FlowShop FlowShop.Game.Projection.Bundle.Apply Traversal Literature
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
variable {p : Parameters} {a z d L e : ℕ} {A : Algorithm} {j : Scale}

def Den (p : Parameters) (a z d : ℕ) := factor (overhead a p.A) z d

theorem consequence (fit : Fits 501 100 d)
    (quality : Guarantees A j L 1 (Den p a z d))
    {r : Request} {c : Call} (h : CorrectCall p a z d L r c) :
    c.scalar ≤ c.charge ∧ c.charge ≤ (r.q+2)^MatrixPlan.degree (overhead a p.A) z ∧
    (c.reply d A = true ↔ ∃ w : Bits, w.length = r.k ∧ r.F.sat r.x (r.v++w) = true) :=
  ⟨h.2.1,h.1.bound,((h.1.run fit.1 quality).reply).correct⟩

/-- The implementation need only emit the comparison bit. In particular,
a solver returning a large schedule may first truncate its objective. -/
def Runs (p : Parameters) (a z d L : ℕ) (A : Algorithm)
    {K : Type} [Fintype K] (R : Track.Rule K) (e : ℕ) :=
  ∀ r : Request, ∃ c : Call, CorrectCall p a z d L r c ∧
    ∃ pair : ℕ × ℕ, R.Stable r.q r.bits.length r.bits ((r.q+2)^e) pair ∧
      decide (pair.1 ≤ pair.2) = c.reply d A

theorem decision {K : Type} [Fintype K] {R : Track.Rule K}
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d))
    (sim : Runs p a z d L A R e) :
    (R.compile.source (Track.Rule.exponent K e)).direct.Spec := by
  constructor
  intro F x v k w ok
  obtain ⟨len,clean,good⟩ := ((R.compile.source _).direct.valid_iff _ w).mp ok
  have clearTable : clear (F.input x v k).length w :=
    ((chosenShape (F.input x v k).length).check_complete w).mpr ⟨clean,good⟩
  let r : Request := ⟨F,x,v,k,w,(admit_iff _ _).mpr ⟨len,clearTable⟩⟩
  obtain ⟨c,h,pair,stable,same⟩ := sim r
  have result : (R.compile.decision (Track.Rule.exponent K e) r.q).run (read [] r.bits) =
      c.reply d A := by
    unfold Machine.decision
    rw [← r.length]
    exact (R.compare _ _ _ stable).trans same
  exact (Bool.eq_iff_iff.mp result).trans (consequence fit quality h).2.2

theorem finish {M : Machine} {c : ℕ} (spec : (M.source c).direct.Spec) : M.Result c := by
  obtain ⟨u,hu⟩ := (M.source c).inputs (M.budget c)
  have b := (M.source c).direct.bounds hu
  obtain ⟨r,row⟩ := b.row
  obtain ⟨K,cnf⟩ := Sampling.cnf_poly spec b.budget row
  exact ⟨spec,Machine.extracted spec,(M.source c).direct.solve_iff spec,b.subpower spec,
      K,2*degree (Sampling.Direct.exponent alphabet u)+2,cnf⟩

theorem alternative {K : Type} [Fintype K] {R : Track.Rule K} {N : ℕ}
    (fit : Fits 501 100 d) (feasible : Feasible A)
    (sim : Runs p a z d (2*N) A R e) (j : Scale) :
    Counterexample A j N (1/(Den p a z d:ℝ)) ∨
      R.compile.Result (Track.Rule.exponent K e) := by
  by_cases quality : Guarantees A j (2*N) 1 (Den p a z d)
  · exact .inr (finish (decision fit quality sim))
  have six := fit.1
  exact .inl (bad_input feasible (positive_denominator _ _ _ _ (by omega)) quality)

end
end SharpFlow.Advice.Eliminate.Closing.FromSAT
