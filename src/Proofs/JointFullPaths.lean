import JointExternalLocal
namespace SharpFlow.Advice.Eliminate.Closing
open Literature Traversal FlowShop.Game.Projection
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500
variable {a h z : ℕ}

def fixedContext (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h) (ds : DS14) (graphs : FHYGraph) :
    Context a h z 501 100 :=
  context ha ex hz decoder (repeat_at ds (by omega)) (fixed_graph graphs)
    (240*depth) (fun _ => final_potential)

theorem reduction_from_local (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h) (ds : DS14) (graphs : FHYGraph) :
    ∃ d, Lower (fixedContext ha ex hz decoder ds graphs) d :=
  Context.lower _

theorem all_scales (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h) (ds : DS14) (graphs : FHYGraph) :
    let C := fixedContext ha ex hz decoder ds graphs
    ∃ d : ℕ, 0 < factor h z d ∧
      (∀ q, ∃ w : Bits, Admissible q w) ∧
      ∀ (L : ℕ) (A : Algorithm) (j : Scale),
        Guarantees A j L 1 (factor h z d) →
        (∃ choose : ∀ r, Recipe C L r,
          ∀ r : Request, ((choose r).call.reply d A = true ↔
          ∃ w : Bits, w.length = r.k ∧ r.F.sat r.x (r.v++w) = true) ∧
          (choose r).call.scalar ≤ (choose r).call.charge ∧
          (choose r).call.charge ≤ (r.q+2)^MatrixPlan.degree h z) ∧
        (∀ (choose : ∀ r, Recipe C L r) (M : Machine) (c : ℕ),
          Executes choose d M c A → M.Result c) := by
  intro C
  obtain ⟨d,dp,tables,exRecipes,impl⟩ := reduction_from_local ha ex hz decoder ds graphs
  refine ⟨d,dp,tables,?_⟩
  intro L A j approx
  obtain ⟨s⟩ := exRecipes L
  exact ⟨⟨s,fun r => ⟨((impl L s).2 A j approx).1 r,(impl L s).1 r⟩⟩,
    fun choose => ((impl L choose).2 A j approx).2⟩

end
end SharpFlow.Advice.Eliminate.Closing
