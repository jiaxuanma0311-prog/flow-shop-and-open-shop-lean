import JointFullPaths
import JointGeneral
namespace SharpFlow.Advice.Eliminate
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Orders Joint.Table
open Traversal Literature Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def CutoffA (b : ℕ) := max (240*depthFactor (2^b)) (threshold b)

def EntropyFor {b P : ℕ} (R : Raw P (2^(D b P)) (Traversal.Ω b P)) :=
  ∀ e (he : e < P) (A : Finset (ℕ × ℕ)),
    (A.card:ℝ)/(↑(2^(D b P):ℕ):ℝ) < Forest.cap (R.gen e he).c (R.gen e he).j →
    7*Fintype.card (Traversal.Ω b P) ≤
      8*(univ.filter (fun w => Window.Reads (R.family.path e w) A)).card →
    let g := R.gen e he
    let K := Good A (R.family.path e) R.split
    0 < Fintype.card K ∧
    (∑ k : K, Reveal.kl (g.sample A k.val).F (refLaw A (Forest.cap g.c g.j))) /
        (Fintype.card K:ℝ) ≤ 1100

theorem appendix_A (graph : FHYGraph) :
    ∃ d : ℕ, 6 ≤ d ∧ ∀ (b i : ℕ) (hb : 26 ≤ b), CutoffA b ≤ i+2 →
    ∀ w : Bits, (¬ ∃ y : Bits, y.length = (shapeFor i (by omega : 2 ≤ b)).proofBits ∧
      (shapeFor i (by omega : 2 ≤ b)).check w y = true) →
    ∃ R : Raw (i+2) (2^(D b (i+2))) (Traversal.Ω b (i+2)),
      Ready (by omega : 2 ≤ b) (by omega) R ∧ Claims R ∧ EntropyFor R ∧
      Fintype.card (Traversal.Ω b (i+2)) ≤ 2^((1+2*depthFactor (2^b)+
        2*(depthFactor (2^b)+1)*(b+793+1000))*(i+2)) ∧
      ∀ e, e < i+2 → Window.PathBound (R.family.path e) 1 d (2^(D b (i+2))) (i+2) := by
  obtain ⟨d,six,bound⟩ := paths_general
  refine ⟨d,six,?_⟩
  intro b i hb size w ok
  obtain ⟨large,big⟩ := max_le_iff.mp size
  have graphs : Graphs b (i+2) := fun _ _ => fixed_graph graph _
  obtain ⟨R,v,claims⟩ := checked_paths (by omega : 2 ≤ b) large graphs w ok
  refine ⟨R,v,claims,v.claim_A3_average hb large big,?_,bound _ _ _ _ R v hb large big⟩
  rw [seed_bits]
  exact Nat.pow_le_pow_right (by decide) (Seed.Existence.branch_linear _ _ _ (by omega))
end
end SharpFlow.Advice.Eliminate
