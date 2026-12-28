import RoutePlan

namespace SharpFlow.Advice.Eliminate.Sources
open FlowShop FlowShop.CurrentPaths FlowShop.Game FlowShop.Game.Projection
open Joint.Forest Traversal
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2500000
variable {a h z d L : ℕ} {B H : ℝ} (s : Sources a h z B H)

/-- The advice and walks are fixed before the approximation algorithm
    is consulted. The same object witnesses the charge and the answer. -/
theorem measured_test (fit : Fits B H d) (F : Formula) (x v : Bits) (k : ℕ)
    (w : Bits) (ok : clear (F.input x v k).length w) :
    ∃ (result : Algorithm → Bool) (cost : ℕ),
      MatrixPlan (s.cutoff L) L a h z d F x v k result cost := by
  let q := (F.input x v k).length
  by_cases hq : q ≤ s.cutoff L
  · exact ⟨fun _ => (allBits k).any (fun u => F.sat x (v++u)),0,.small hq⟩
  let i := Prime.row q
  obtain ⟨pr,lo,le,hi⟩ := Prime.scale (M:=s.bound L) (q:=q) (lt_of_not_ge hq)
  letI : Fact (i+2).Prime := ⟨pr⟩
  obtain ⟨base,size,threshold,large,big⟩ := parts s.start (8^z) L 512 (240*depth) (i+2) lo
  obtain ⟨g⟩ := Compact.build (t:=i+1) F x v k s.ha s.ex s.hz size le hi
    (s.init F x v k) s.step (s.finish (i+2) size) s.ds
  by_cases legal : ∀ y, ∃ l, g.M.game.valid y l
  · obtain ⟨p⟩ := g.ports
    letI : LinearOrder g.Tape := LinearOrder.lift' (Fintype.equivFin g.Tape)
      (Fintype.equivFin g.Tape).injective
    obtain ⟨R,r,claims⟩ := checked_paths (by decide : 2 ≤ 26) big
      (fun j _ => s.graphs _) w ok
    have entropy := r.capacity big fit (s.localBounds i base R r claims)
    obtain ⟨inner,si⟩ := s.graphs.chooseWalk (g.First p legal × Domain i)
    choose outer so using fun y => s.graphs.chooseWalk (g.Letter p legal y (Domain i) WalkPort)
    exact ⟨_,_,.matrix g rfl p legal inner outer (si _ _) (fun y => so y _ _)
      large threshold R r.ki r.ui (r.estimates entropy)⟩
  exact ⟨_,_,.illegal g legal⟩

theorem measured_by_length (L : ℕ) (fit : Fits B H d) (q : ℕ) :
    ∃ w : Bits, w.length = (chosenShape q).bits ∧ clear q w ∧
    ∀ (F : Formula) (x v : Bits) (k : ℕ), (F.input x v k).length = q →
    ∃ (result : Algorithm → Bool) (cost : ℕ),
      MatrixPlan (s.cutoff L) L a h z d F x v k result cost ∧
      cost ≤ (q+2)^MatrixPlan.degree h z ∧
      ∀ (A : Algorithm) (j : Scale),
        Guarantees A j L 1 (denominator h z (seedFactor depth alphabet) d) →
        (result A = true ↔ ∃ u : Bits, u.length = k ∧ F.sat x (v++u) = true) := by
  obtain ⟨w,hw,ok⟩ := one_table q
  refine ⟨w,hw,ok,?_⟩
  intro F x v k length
  obtain ⟨answer,cost,exec⟩ := s.measured_test (L:=L) fit F x v k w (length.symm ▸ ok)
  exact ⟨answer,cost,exec,length ▸ exec.bound,fun _ _ quality =>
    ((exec.run fit.1 quality).reply).correct⟩

end
end SharpFlow.Advice.Eliminate.Sources
#print axioms SharpFlow.Advice.Eliminate.Sources.measured_by_length
