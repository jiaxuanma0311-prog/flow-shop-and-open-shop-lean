import JointPrime
namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection Traversal
noncomputable section

/-- Dependencies shared by every input. No family of SAT decisions or
approximating schedules is supplied. -/
structure Sources (a h z : ℕ) (B H : ℝ) where
  ha : 10 ≤ a
  ex : 25 + 8*a ≤ 6*h
  hz : 1024*a ≤ z
  Inv : Bundle → ℕ → Prop
  init : ∀ (F : Formula) (x v : Bits) (k l : ℕ), (F.input x v k).length ≤ l →
    Inv (Bundle.base (predicate F x v k)) l
  step : Bundle.LocalConstruction Inv a h
  finish : ∀ (p : ℕ) [Fact p.Prime], 8^z ≤ p →
    ∀ (M : Bundle) (u : ℕ), Inv M u → M.game.LocalSizes u a →
      Nonempty (M.Verifier p u a)
  ds : ∀ M : Bundle, M.game.RepetitionAt z
  graphs : GraphTheorem
  start : ℕ
  localBounds : ∀ i, start ≤ i+2 → LocalBounds i B H

def chosenShape (q : ℕ) := shapeFor (Prime.row q) (by decide : 2 ≤ 26)
def clear (q : ℕ) (w : Bits) :=
  ¬ ∃ y : Bits, y.length = (chosenShape q).proofBits ∧ (chosenShape q).check w y = true

theorem one_table (q : ℕ) : ∃ w : Bits, w.length = (chosenShape q).bits ∧ clear q w := by
  obtain ⟨w,len,clean,pass⟩ := (chosenShape q).encoded_good
  exact ⟨w,len,((chosenShape q).check_complete w).mpr ⟨clean,pass⟩⟩

namespace Sources
variable {a h z d L : ℕ} {B H : ℝ} (s : Sources a h z B H)
def bound (L : ℕ) := s.start + 8^z + L + 512 + 240*depth
def cutoff (L : ℕ) := 2^(s.bound L+4)

theorem parts (x y z w t p : ℕ) (h : x + y + z + w + t ≤ p) :
    x ≤ p ∧ y ≤ p ∧ z ≤ p ∧ w ≤ p ∧ t ≤ p := by omega

theorem test (fit : Fits B H d) (F : Formula) (x v : Bits) (k : ℕ)
    (w : Bits) (ok : clear (F.input x v k).length w) :
    ∃ result : Algorithm → Bool, ∀ A,
      Generated A (s.cutoff L) L a h z depth alphabet 1 d F x v k (result A) := by
  let q := (F.input x v k).length
  by_cases hq : q ≤ s.cutoff L
  · exact ⟨fun _ => (allBits k).any (fun u => F.sat x (v++u)),fun _ => .short hq⟩
  let i := Prime.row q
  obtain ⟨pr,lo,le,hi⟩ := Prime.scale (M:=s.bound L) (q:=q) (lt_of_not_ge hq)
  letI : Fact (i+2).Prime := ⟨pr⟩
  obtain ⟨base,size,threshold,large,big⟩ := parts s.start (8^z) L 512 (240*depth) (i+2) lo
  obtain ⟨g⟩ := Compact.build (t:=i+1) F x v k s.ha s.ex s.hz size le hi
    (s.init F x v k) s.step (s.finish (i+2) size) s.ds
  exact matrix_query (i:=i) g s.graphs big large threshold fit (s.localBounds i base) w ok

/-- One advice string works for every query of a given padded length,
simultaneously for all algorithms satisfying any one of the three bounds.
This statement does not assert a uniform cost for finding the decisions. -/
theorem by_length (L : ℕ) (fit : Fits B H d) (q : ℕ) :
    ∃ w : Bits, w.length = (chosenShape q).bits ∧ clear q w ∧
    ∀ (F : Formula) (x v : Bits) (k : ℕ), (F.input x v k).length = q →
    ∃ result : Algorithm → Bool, ∀ A,
      Generated A (s.cutoff L) L a h z depth alphabet 1 d F x v k (result A) ∧
      ∀ j : Scale, Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d) →
        (result A = true ↔ ∃ u : Bits, u.length = k ∧ F.sat x (v++u) = true) := by
  obtain ⟨w,hw,ok⟩ := one_table q
  refine ⟨w,hw,ok,?_⟩
  intro F x v k length
  obtain ⟨answer,out⟩ := s.test (L:=L) fit F x v k w (length.symm ▸ ok)
  exact ⟨answer,fun A => ⟨out A,fun _ quality => decides (out A) fit quality⟩⟩

end Sources
end
end SharpFlow.Advice.Eliminate
