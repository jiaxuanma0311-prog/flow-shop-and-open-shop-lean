import GapGameApplyStep
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical SharpFlow.Advice.Eliminate.Literature
noncomputable section
set_option synthInstance.maxSize 1600
variable {M : Bundle} {u a top z t : ℕ} {p : Parameters}

theorem descend {V : Type} [Fintype V] {φ : (V → Bool) → Bool}
    (graphs : FHYGraph) (provide : Available p) (ok : p.Fits a)
    (large : minimum p a ≤ u) (n : ℕ)
    (init : Maintained M (u^(8^n)) a)
    (old : Bounded φ M.game top (u^(8^n)) a (overhead a p.A)) :
    ∃ out : Bundle, Maintained out u a ∧ Bounded φ out.game top u a (overhead a p.A) := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at init old
    exact ⟨M,init,old⟩
  | succ n ih =>
    have hu := (available large).1
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ',pow_mul] at init old
    obtain ⟨mid,ready,done⟩ := ih big init old
    obtain ⟨r,nxt⟩ := step graphs provide ok large ready done.sizes
    have g := done.reduce r.D r.good r.dec r.step r.perm r.gap hu r.ds
      (r.coding hu) r.queries r.seeds (enough ok.1) r.pr r.limit
    exact ⟨r.next hu,nxt,g⟩

open SharpFlow.Advice
/-- SAT queries use only the local decoder in its parameter range.
    No assumption on arbitrary compact games, or on small scales,
    enters the descent. -/
theorem build [Fact (t+1).Prime]
    (F : Eliminate.Formula) (x v : Bits) (k : ℕ)
    (graphs : FHYGraph) (ds : DS14) (provide : Available p) (ok : p.Fits a)
    (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1)) :
    Nonempty (Eliminate.Compact F x v k t a (overhead a p.A) z) := by
  have ha := ok.1
  have hb : 10 ≤ a := by omega
  have h₀ : 16 ≤ minimum p a := le_max_left _ _
  obtain ⟨w,hw,_,hu,size⟩ := choose_scale hb hz
    ((Nat.pow_le_pow_left (show 8 ≤ minimum p a by omega) _).trans large)
  have hw' := (Nat.pow_le_pow_iff_left (by omega : z ≠ 0)).mp (large.trans hw)
  have hN : 2*w ≤ (F.input x v k).length := calc
    2*w ≤ (2*w)^(32*a) := Nat.le_self_pow (by omega) _
    _ ≤ ((2*w)^(32*a))^16 := Nat.le_self_pow (by decide) _
    _ ≤ _ := size.trans lo
  obtain ⟨j,hj,topSize⟩ := largest_scale (by omega : 2 ≤ 2*w) hN
  have ht : 2 ≤ (2*w)^(8^j) :=
    (show 2 ≤ 2*w by omega).trans (Nat.le_self_pow (by positivity) _)
  obtain ⟨M,⟨_,⟨P⟩⟩,c⟩ := descend graphs provide ok (show minimum p a ≤ 2*w by omega) j
    ⟨first F x v k,start ha F x v k ht hj⟩
    (Bounded.start (Eliminate.predicate F x v k) (by omega) hb
      ((Eliminate.Compact.vars F x v k).trans hj))
  obtain ⟨B⟩ := finish_net (P:=t+1) M _ (P.toCompact.ready (by omega)) c.sizes
  exact ⟨⟨M,w,_,B,size,hu,hw,c,topSize,hi,repeat_at ds (by omega) M⟩⟩

#print axioms descend
#print axioms build
end
end FlowShop.Game.Projection.Bundle.Apply

