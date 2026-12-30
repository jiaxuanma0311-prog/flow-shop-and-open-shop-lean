import GapGameWorkSeries
import GapGameWorkCache
namespace FlowShop.Game.Projection.Bundle.Apply.Work
open Classical SharpFlow.Advice SharpFlow.Advice.Eliminate.Literature
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1200000
variable {p : Parameters} {a t z : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)

/-- A compact game for an actual query together with the sum of its
    decoder calls, port compilation, edge and pin table passes, and
    field searches. This bound does not account for generating the
    descriptions between stages or simulating a Turing machine. -/
theorem query [Fact (t+1).Prime]
    (F : Eliminate.Formula) (x v : Bits) (k : ℕ)
    (ds : DS14) (ok : p.Fits a)
    (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1)) :
    ∃ (g : Eliminate.Compact F x v k t a (overhead a p.A) z) (bills : List ℕ),
      Trace H D a (base (Eliminate.predicate F x v k)) g.top (2*g.w) g.M bills ∧
      bills.sum ≤ total H D (F.input x v k).length a := by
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
  obtain ⟨M,bills,path,⟨_,⟨P⟩⟩,c,len,fee⟩ := stages H D ok (show minimum p a ≤ 2*w by omega) j
    ⟨first F x v k,start ha F x v k ht hj⟩
    (Bounded.start (Eliminate.predicate F x v k) (by omega) hb
      ((Eliminate.Compact.vars F x v k).trans hj)) topSize le_rfl (Eliminate.Compact.vars F x v k)
  obtain ⟨B⟩ := finish_net (P:=t+1) M _ (P.toCompact.ready (by omega)) c.sizes
  refine ⟨⟨M,w,_,B,size,hu,hw,c,topSize,hi,repeat_at ds (by omega) M⟩,bills,path,?_⟩
  have jsize : j ≤ (F.input x v k).length^8 := calc
    _ ≤ 2^j := Nat.lt_two_pow_self.le
    _ ≤ 8^j := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(8^j) := Nat.lt_two_pow_self.le
    _ ≤ (2*w)^(8^j) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := topSize
  have h := bills.sum_le_card_nsmul _ fee
  rw [smul_eq_mul,len] at h
  exact h.trans (Nat.mul_le_mul_right _ jsize)

#print axioms query
#print axioms polynomial_total
#print axioms Packet.stored
#print axioms Batch.query
end
end FlowShop.Game.Projection.Bundle.Apply.Work

