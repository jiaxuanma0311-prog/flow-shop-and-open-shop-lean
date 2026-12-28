import GapGameWorkBuildUpdate
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option synthInstance.maxSize 6000
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
variable {M : Bundle} {u a top N : ℕ} {V : Type} [Fintype V]
    {φ : (V → Bool) → Bool} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) {D : Provider p} (Q : Tables D)

/-- The staged output, its actual gate accessors and the bills of
    the calls made in obtaining it. -/
structure Layers (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)
    {V : Type} [Fintype V] (φ : (V → Bool) → Bool) (top u a N n : ℕ) where
  M : Bundle
  source : Source M u a
  bills : List ℕ
  chain : Bounded φ M.game top u a (overhead a p.A)
  count : bills.length = n
  each : ∀ bill ∈ bills, bill ≤ perStep H D N a

noncomputable def produce (ok : p.Fits a)
    (init : Source M top a) (old : Bounded φ M.game top top a (overhead a p.A))
    (high : top ≤ N^8) (base : Fintype.card V ≤ N)
    (n u : ℕ) (large : minimum p a ≤ u) (hs : u^(8^n) = top) :
    Layers H D φ top u a N n := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at hs
    subst u
    exact ⟨M,init,[],old,rfl,by simp⟩
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ',pow_mul] at hs
    let prev := ih (u^8) big hs
    let q := prev.source.step H Q ok large prev.chain.sizes
    have t : u^8 ≤ top := (Nat.le_self_pow (by positivity : (8:ℕ)^n ≠ 0) _).trans hs.le
    have paid := q.bound prev.chain high t base
    refine ⟨q.game,q.source,q.charge::prev.bills,paid.1,by simp [prev.count],?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact paid.2
    · exact prev.each j m

theorem Layers.cost {n : ℕ} (output : Layers H D φ top u a N n) (short : n ≤ N) :
    output.bills.sum ≤ total H D N a := by
  have h := output.bills.sum_le_card_nsmul _ output.each
  rw [smul_eq_mul,output.count] at h
  exact h.trans (Nat.mul_le_mul_right _ (short.trans (Nat.le_self_pow (by decide) _)))

#print axioms produce
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
