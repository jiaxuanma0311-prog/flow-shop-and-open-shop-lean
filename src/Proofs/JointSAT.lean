import JointLocal
import JointInstance
namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.CurrentPaths FlowShop.Game FlowShop.Game.Projection
open Joint.Forest Traversal SharpFlow.Tests
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

abbrev WalkPort := Fin (2^13)
def GraphTheorem := ∀ (X : Type) [Fintype X], Graph X

theorem GraphTheorem.walk (H : GraphTheorem) (X : Type) [Fintype X] :
    ∃ port : X → WalkPort → X, Spectral port := by
  obtain ⟨A,h,norm⟩ := H X
  obtain ⟨p,e⟩ := Tests.Ports.realize h
  refine ⟨fun x i => p i x,?_⟩
  intro g hg
  rw [e,Fintype.card_fin]
  exact norm g hg

theorem invariance {X Z : Type} [ix : Fintype X] [iz : Fintype Z]
    {p : X → Z → X} (h : Spectral p) (f : Fintype X) (g : Fintype Z) :
    @Spectral X Z f g p := by
  rw [Subsingleton.elim f ix,Subsingleton.elim g iz]
  exact h

theorem GraphTheorem.chooseWalk (H : GraphTheorem) (X : Type) [base : Fintype X] :
    ∃ port : X → WalkPort → X, ∀ f g, @Spectral X WalkPort f g port := by
  obtain ⟨p,h⟩ := H.walk X
  exact ⟨p,invariance h⟩

abbrev depth := depthFactor (2^26)
abbrev alphabet := 26+793
abbrev Domain (i : ℕ) := Traversal.Ω 26 (i+2)

variable {i d a h z cutoff L k : ℕ} {F : Formula} {x v : Bits}
    {B H : ℝ}
def LocalBounds (i : ℕ) (B H : ℝ) :=
  ∀ R : Raw (i+2) (2^(Joint.Family.D 26 (i+2))) (Domain i),
    Ready (by decide : 2 ≤ 26) (by omega) R → Claims R → Comparisons R B H

theorem legal_query {t C α J : ℕ} {X : Type} [Fintype X] [Nonempty X] [Fact (t+1).Prime]
    (g : Compact F x v k t a h z) (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ u, g.M.game.valid y u)
    [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.Y)]
    (graphs : GraphTheorem)
    (large : 512 ≤ t+1) (threshold : L ≤ t+1)
    (R : Raw (t+1) J X) (ki : Fintype.card R.I ≤ 2^(t+1).log2)
    (ui : Fintype.card R.U ≤ 2^(Raw.rest (t+1) C α))
    (entropy : R.Estimates 1 d) :
    ∃ result : Algorithm → Bool, ∀ A,
      Generated A cutoff L a h z C α 1 d F x v k (result A) := by
    obtain ⟨inner,si⟩ := graphs.chooseWalk (g.First p legal × X)
    choose outer so using fun y => graphs.chooseWalk (g.Letter p legal y X WalkPort)
    let evaluate : Algorithm → Bool := fun A =>
      let m := g.machines p legal inner outer R.family
      let n := g.jobs p legal X WalkPort WalkPort
      let r := g.matrix p legal inner outer R.family
      decide ((4*d*512^2)*⌊A.time m n r⌋₊ ≤ 1*(t+1)^3*volume m n (t+1))
    refine ⟨evaluate,?_⟩
    intro A
    exact Generated.of_raw (A:=A) (cutoff:=cutoff) (u:=1)
      (C:=C) (α:=α) (d:=d) (L:=L) (Ω:=X) (Z:=WalkPort) (U:=WalkPort)
      g p legal inner outer R ki ui (Fintype.card_fin (2^13)) (Fintype.card_fin (2^13))
      (si _ _) (fun y => so y _ _) large threshold entropy

theorem game_query {t C α J : ℕ} {X : Type} [Fintype X] [Nonempty X] [Fact (t+1).Prime]
    (g : Compact F x v k t a h z) (graphs : GraphTheorem)
    (large : 512 ≤ t+1) (threshold : L ≤ t+1)
    (R : Raw (t+1) J X) (ki : Fintype.card R.I ≤ 2^(t+1).log2)
    (ui : Fintype.card R.U ≤ 2^(Raw.rest (t+1) C α))
    (entropy : R.Estimates 1 d) :
    ∃ result : Algorithm → Bool, ∀ A,
      Generated A cutoff L a h z C α 1 d F x v k (result A) := by
  by_cases legal : ∀ y, ∃ l, g.M.game.valid y l
  · obtain ⟨p⟩ := g.ports
    letI : LinearOrder g.Tape := LinearOrder.lift' (Fintype.equivFin g.Tape)
      (Fintype.equivFin g.Tape).injective
    exact legal_query g p legal graphs large threshold R ki ui entropy
  · exact ⟨fun _ => false,fun _ => .illegal g legal⟩

/-- The game and the table are selected before any test of the optimum.
This is existence on a given SAT query, without a circuit size claim. -/
theorem matrix_query [Fact (i+2).Prime] (g : Compact F x v k (i+1) a h z)
    (graphs : GraphTheorem) (big : 240*depth ≤ i+2)
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (fit : Fits B H d) (localBounds : LocalBounds i B H)
    (w : Bits) (ok : ¬ ∃ y : Bits, y.length = (shapeFor i (by decide : 2 ≤ 26)).proofBits ∧
      (shapeFor i (by decide : 2 ≤ 26)).check w y = true) :
    ∃ result : Algorithm → Bool, ∀ A,
      Generated A cutoff L a h z depth alphabet 1 d F x v k (result A) := by
  obtain ⟨R,r,claims⟩ := checked_paths (by decide : 2 ≤ 26) big (fun j _ => graphs _) w ok
  have entropy := r.capacity big fit (localBounds R r claims)
  exact game_query g graphs large threshold R r.ki r.ui (r.estimates entropy)

theorem decides {A : Algorithm} {j : Scale} {result : Bool}
    (computed : Generated A cutoff L a h z depth alphabet 1 d F x v k result)
    (fit : Fits B H d)
    (quality : Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d)) :
    result = true ↔ ∃ t : Bits, t.length = k ∧ F.sat x (v++t) = true := by
  have hd : 6 ≤ d := fit.1
  exact (((computed.produced (by decide) (by omega)).execution
    (by decide) (by omega) quality).reply).correct
end
end SharpFlow.Advice.Eliminate
