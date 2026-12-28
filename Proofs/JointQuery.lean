import JointSAT
namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection Traversal
noncomputable section
variable {i d a h z L k : ℕ} {F : Formula} {x v : Bits} {B H : ℝ}

/-- Pointwise correctness for each padded query, for all three parameters.
No game, path bound, schedule, or successful advice is supplied. The
existentials are mathematical choices, not a uniform generation theorem. -/
theorem query_equivalence [Fact (i+2).Prime]
    (ha : 10 ≤ a) (ex : 25 + 8*a ≤ 6*h)
    (hz : 1024*a ≤ z) (big : 8^z ≤ i+2)
    (lo : i+2 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(i+2))
    {Inv : Bundle → ℕ → Prop}
    (init : ∀ l, (F.input x v k).length ≤ l → Inv (Bundle.base (predicate F x v k)) l)
    (localStep : Bundle.LocalConstruction Inv a h)
    (finish : ∀ (M : Bundle) (u : ℕ), Inv M u → M.game.LocalSizes u a →
       Nonempty (M.Verifier (i+2) u a))
    (ds : ∀ M : Bundle, M.game.RepetitionAt z)
    (graphs : GraphTheorem) (size : 240*depth ≤ i+2)
    (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (fit : Fits B H d) (localBounds : LocalBounds i B H) :
    let S := shapeFor i (by decide : 2 ≤ 26)
    (∃ w : Bits, w.length = S.bits ∧
      ¬ ∃ y : Bits, y.length = S.proofBits ∧ S.check w y = true) ∧
    ∀ w : Bits, (¬ ∃ y : Bits, y.length = S.proofBits ∧ S.check w y = true) →
      ∃ test : Algorithm → Bool, ∀ A,
        Generated A 0 L a h z depth alphabet 1 d F x v k (test A) ∧
        ∀ j : Scale, Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d) →
          (test A = true ↔ ∃ u : Bits, u.length = k ∧ F.sat x (v++u) = true) := by
  intro S
  obtain ⟨g⟩ := Compact.build (t:=i+1) F x v k ha ex hz big lo hi init localStep finish ds
  constructor
  · obtain ⟨w,len,clean,pass⟩ := S.encoded_good
    exact ⟨w,len,(S.check_complete w).mpr ⟨clean,pass⟩⟩
  intro w ok
  obtain ⟨test,produced⟩ := matrix_query (cutoff:=0) g graphs size large threshold fit localBounds w ok
  exact ⟨test,fun A => ⟨produced A,fun _ quality => decides (produced A) fit quality⟩⟩
end
end SharpFlow.Advice.Eliminate
