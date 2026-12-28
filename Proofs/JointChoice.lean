import GapGameApplyMain
import JointAlternatives
import JointPathFamily
import JointPrimeUse
namespace SharpFlow.Advice.Eliminate.Closing.FromSAT
open FlowShop FlowShop.CurrentPaths FlowShop.Game.Projection
open Traversal Literature Bundle.Apply
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 5000
variable {p : Parameters} {a z d L : ℕ}

def bound (p : Parameters) (a z L : ℕ) :=
  Joint.Orders.threshold 26 + (minimum p a)^z + L + 512 + 240*depth
def cutoff (p : Parameters) (a z L : ℕ) := 2^(bound p a z L+4)

def CorrectCall (p : Parameters) (a z d L : ℕ) (r : Request) (c : Call) :=
  Valid (cutoff p a z L) L a (overhead a p.A) z d r.F r.x r.v r.k c

/-- The cutoff includes the decoder threshold, not just a bound
on the number of repetitions. No decoder is requested below it. -/
theorem construct (graphs : FHYGraph) (ds : DS14) (input : Available p)
    (ok : p.Fits a) (hz : 1024*a ≤ z) (fit : Fits 501 100 d)
    (L : ℕ) (r : Request) :
    ∃ c : Call, CorrectCall p a z d L r c := by
  suffices h : ∃ (answer : Algorithm → Bool) (cost : ℕ),
      MatrixPlan (cutoff p a z L) L a (overhead a p.A) z d r.F r.x r.v r.k answer cost by
    obtain ⟨_,_,plan⟩ := h
    obtain ⟨c,hc,_⟩ := concrete plan
    exact ⟨c,hc⟩
  by_cases hq : r.q ≤ cutoff p a z L
  · exact ⟨_,_,.small hq⟩
  let i := Prime.row r.q
  obtain ⟨pr,lo,le,hi⟩ := Prime.scale (M:=bound p a z L) (q:=r.q) (lt_of_not_ge hq)
  letI : Fact (i+2).Prime := ⟨pr⟩
  obtain ⟨base,size,threshold,large,big⟩ := Sources.parts
    (Joint.Orders.threshold 26) ((minimum p a)^z) L 512 (240*depth) (i+2) lo
  obtain ⟨g⟩ := Bundle.Apply.build (t:=i+1) (z:=z) r.F r.x r.v r.k graphs ds input ok hz size le hi
  by_cases legal : ∀ y, ∃ l, g.M.game.valid y l
  · obtain ⟨ports⟩ := g.ports
    letI : LinearOrder g.Tape := LinearOrder.lift' (Fintype.equivFin g.Tape)
      (Fintype.equivFin g.Tape).injective
    have G := fixed_graph graphs
    obtain ⟨R,v,claims⟩ := checked_paths (by decide : 2 ≤ 26) big
      (fun _ _ => G _) r.w ((admit_iff _ _).mp r.legal).2
    have entropy := v.capacity big fit (closed_local big base R v claims)
    obtain ⟨inner,si⟩ := G.chooseWalk (g.First ports legal × Domain i)
    choose outer so using fun y => G.chooseWalk (g.Letter ports legal y (Domain i) WalkPort)
    exact ⟨_,_,.matrix g rfl ports legal inner outer (si _ _) (fun y => so y _ _)
      large threshold R v.ki v.ui (v.estimates entropy)⟩
  exact ⟨_,_,.illegal g legal⟩

end
end SharpFlow.Advice.Eliminate.Closing.FromSAT
