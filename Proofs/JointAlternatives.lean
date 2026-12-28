import JointWitness
namespace SharpFlow.Advice.Eliminate.Closing
open FlowShop
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000

variable {a h z d L : ℕ} {B H : ℝ} {C : Context a h z B H}

/-- The machine need not compute the same classical choice of bases, walks,
or vertex numberings as any prechosen selector. Each call must be a legal
output of the reduction, with both operands materialized. -/
def Produces (C : Context a h z B H) (L d : ℕ) (A : Algorithm) (M : Machine) (c : ℕ) :=
  ∀ r : Request, ∃ g : Recipe C L r, M.outputs r.q r.bits.length ((r.q+2)^c)
    r.bits (Call.operands d A g.call)

def CountedCNF (M : Machine) (c : ℕ) :=
  let D := (M.source c).direct
  ∃ (spec : D.Spec) (K e : ℕ), ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
    (Sampling.decideCNF D spec i j k = true ↔ Satisfiable i j k) ∧
    Sampling.cnfCharge D spec i j k ≤ K * (m+n+1)^e

theorem Context.alternative (C : Context a h z B H) :
    ∃ d : ℕ, 0 < factor h z d ∧
      ∀ (j : Scale) (A : Algorithm), Feasible A → ∀ (N : ℕ) (M : Machine) (c : ℕ),
      Produces C (2*N) d A M c →
      Counterexample A j N (1/(factor h z d:ℝ)) ∨ CountedCNF M c := by
  obtain ⟨d,positive,_,_,lower⟩ := C.lower
  refine ⟨d,positive,?_⟩
  intro j A feasible N M c cert
  by_cases g : Guarantees A j (2*N) 1 (factor h z d)
  · choose choice ok using cert
    have run : Executes choice d M c A := ok
    obtain ⟨spec,_,_,_,counted⟩ := ((lower (2*N) choice).2 A j g).2 M c run
    exact Or.inr ⟨spec,counted⟩
  exact Or.inl (bad_input feasible positive g)
end
end SharpFlow.Advice.Eliminate.Closing
