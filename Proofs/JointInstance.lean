import JointClaims
import EliminateTrace
namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Preorder Seed
open Traversal Sampling SharpFlow.Tests
noncomputable section
variable {i b : ℕ}

/-- The alphabet is the branch choice and a walk on 8192 labelled ports. -/
def shapeFor (i : ℕ) (hb : 2 ≤ b) : Shape i (b+793) where
  A := Toss b × PortString (i+2)
  W := width (i+2).log2
  alphabet := alphabet_size (by omega) hb
  window := by
    rw [width,pow_succ]
    have h := Nat.log2_self_le (n:=i+2) (by omega)
    have t : 0 < 2^(i+2).log2 := by positivity
    omega

theorem checked_paths (hb : 2 ≤ b) (big : 240*depthFactor (2^b) ≤ i+2)
    (graphs : Graphs b (i+2)) (w : Bits)
    (ok : ¬ ∃ y : Bits, y.length = (shapeFor i hb).proofBits ∧
      (shapeFor i hb).check w y = true) :
    ∃ R : Raw (i+2) (2^(D b (i+2))) (Traversal.Ω b (i+2)),
      Ready hb (by omega) R ∧ Claims R := by
  have tab := ((shapeFor i hb).check_complete w).mp ok
  obtain ⟨R,r⟩ := with_table hb (by omega : 2 ≤ i+2) big graphs ((shapeFor i hb).table w) tab.2
  exact ⟨R,r,r.claims⟩

theorem checked_exists (hb : 2 ≤ b) (big : 240*depthFactor (2^b) ≤ i+2)
    (graphs : Graphs b (i+2)) :
    ∃ w : Bits, w.length = (shapeFor i hb).bits ∧
    (¬ ∃ y : Bits, y.length = (shapeFor i hb).proofBits ∧ (shapeFor i hb).check w y = true) ∧
    ∃ R : Raw (i+2) (2^(D b (i+2))) (Traversal.Ω b (i+2)),
      Ready hb (by omega) R ∧ Claims R := by
  obtain ⟨w,len,clean,ok⟩ := (shapeFor i hb).encoded_good
  have valid := ((shapeFor i hb).check_complete w).mpr ⟨clean,ok⟩
  exact ⟨w,len,valid,checked_paths hb big graphs w valid⟩

set_option synthInstance.maxSize 3000
theorem ready_instance {A : Algorithm} {cutoff L a h z u d k : ℕ}
    {F : Formula} {x v : Bits}
    [Fact (i+2).Prime] (g : Compact F x v k (i+1) a h z)
    (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
    {Z U : Type} [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
    [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.Y)]
    (inner : g.First p legal × Traversal.Ω b (i+2) → Z → g.First p legal × Traversal.Ω b (i+2))
    (outer : ∀ y, g.Letter p legal y (Traversal.Ω b (i+2)) Z → U →
      g.Letter p legal y (Traversal.Ω b (i+2)) Z)
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (ispec : Spectral inner) (ospec : ∀ y, Spectral (outer y))
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    {hb : 2 ≤ b} {hp : 2 ≤ i+2} {R : Raw (i+2) (2^(D b (i+2))) (Traversal.Ω b (i+2))}
    (vfy : Ready hb hp R) (entropy : CapacityInput R u d) :
    Generated A cutoff L a h z (depthFactor (2^b)) (b+793) u d F x v k
      (let m := g.machines p legal inner outer R.family
       let n := g.jobs p legal (Traversal.Ω b (i+2)) Z U
       let r := g.matrix p legal inner outer R.family
       decide ((4*d*512^2)*⌊A.time m n r⌋₊ ≤ u*(i+2)^3*volume m n (i+2))) :=
  Generated.of_raw g p legal inner outer R vfy.ki vfy.ui iz ou ispec ospec large threshold
    (vfy.estimates entropy)
end
end SharpFlow.Advice.Eliminate
