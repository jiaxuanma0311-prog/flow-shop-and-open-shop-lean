import T2.LinearRepeat
import T2.GameProgram
import JointTerminalState
namespace FinalT2.Linear
open FlowShop.Game FlowShop.Game.Projection FlowShop.Game.Projection.LocalWires
open SharpFlow.Advice SharpFlow.Advice.Eliminate Literature Wiring
open FlowShop.Game.Projection.Bundle.Apply
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxSize 10000
variable {P : ℕ} [Fact P.Prime] {X Y E I J B R S : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Fintype I] [Fintype B] [Fintype J]

def Dichotomy (A : Prop) (T : Test (ZMod P) X Y E I J B R S) : Prop :=
  (A → ∃ (vec : X → ZMod P → Data I B (ZMod P)) (msg : Y → J → ZMod P),
    ∀ e u, orthogonal (vec (T.left e) (-lin (msg (T.right e)) u)) (T.space e u)) ∧
  (¬A → ∀ mu : Fin P → X → Data I B (ZMod P) → ℝ,
    (∀ i x d, 0 ≤ mu i x d) → (∀ i x, ∑ d, mu i x d ≤ 1) →
    ∃ y u, ∀ i, (∑ e, T.game.inc y e * ∑ d, mu i (T.left e) d *
      ind (orthogonal d (T.space e u))) ≤ 3 / (P:ℝ))

theorem of_game {n r w : ℕ} (M : Bundle) (V : M.game.LocalWires (ZMod P) I J)
    (p : M.game.Ports r) (ds : DS14) (hn : 0 < n) (size : P ≤ w^n)
    {A : Prop} (yes : A → M.game.Perfect)
    (no : ¬A → M.game.RobustSound (1 / (↑(2*w):ℝ)^2)) :
    Dichotomy A (repeated V p (4*n)) := by
  refine ⟨fun a => completeness V p (4*n) (yes a),?_⟩
  intro a
  have bad := GameRepeat.repeated ds hn (Fact.out : P.Prime).pos size M (no a)
  exact lemma4 _ (robust V p bad)

open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers GameProgram
variable {p : Parameters} {H : SharpFlow.Tests.Ports.Numbered.Provider}
  {U : Work.Provider p} {a z c : ℕ} {xs : List Clause}

theorem of_formula (ds : DS14) (hz : 0 < z)
    (r : Output H U a z c xs) :
    letI : Fact (t c xs+1).Prime := ⟨(GameInput.prime c xs).1⟩
    letI : Fact (Prime.row (GameProgram.N c xs)+2).Prime := ⟨(GameInput.prime c xs).1⟩
    let g := r.compact
    let s := r.source.state
    letI : DecidableEq g.M.E := r.source.eqE
    letI : DecidableEq g.M.X := r.source.eqX
    letI : DecidableEq g.M.Y := r.source.eqY
    letI := r.source.eqI
    Dichotomy (SAT xs) (repeated (finish g s).wires.wires (numberedPorts g s) (4*z)) := by
  letI : Fact (t c xs+1).Prime := ⟨(GameInput.prime c xs).1⟩
  letI : Fact (Prime.row (GameProgram.N c xs)+2).Prime := ⟨(GameInput.prime c xs).1⟩
  exact of_game _ _ _ ds hz r.enough
    (fun h => r.chain.built.separates.1 ((GameInput.correct c xs).mpr h))
    (fun h => r.chain.built.separates.2 (mt (GameInput.correct c xs).mp h))

#print axioms of_game
#print axioms of_formula
end
end FinalT2.Linear
