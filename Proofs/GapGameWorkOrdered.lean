import GapGameWorkCarry
import GapGameWorkMain

namespace FlowShop.Game.Projection.Bundle.Apply.Work
open Classical SharpFlow.Advice SharpFlow.Advice.Eliminate.Literature
noncomputable section
set_option synthInstance.maxSize 6000
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
variable {M : Bundle} {u a t z top N : ℕ} {V : Type} [Fintype V]
    {φ : (V → Bool) → Bool} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)

/-- All scales inherit the actual dictionaries from the preceding
    output. Only the local NAND descriptions are still certificates. -/
inductive Ordered (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)
    {a : ℕ} {root : Bundle} {top : ℕ} (start : State root top a) :
    (u : ℕ) → (M : Bundle) → State M u a → List ℕ → Prop where
  | first : Ordered H D start top root start []
  | more {u : ℕ} {M : Bundle} {l : List ℕ} {s : State M (u^8) a}
      (prev : Ordered H D start (u^8) M s l)
      (b : Batch s.P) (fromOutput : b.o = s.order) (sameTape : b.I = s.I)
      (ok : p.Fits a) (large : minimum p a ≤ u) (localSize : M.game.LocalSizes (u^8) a) :
      Ordered H D start u _
        (b.carry H s.J (atScale D ok large s.P) ok.1 (available large).1 (step_size large) localSize)
        ((b.round (atScale D ok large s.P) H ok.1 (available large).1 (step_size large)).due H :: l)

theorem stages_ordered (ok : p.Fits a) (large : minimum p a ≤ u) (n : ℕ)
    (init : State M top a) (old : Bounded φ M.game top top a (overhead a p.A))
    (high : top ≤ N^8) (hs : u^(8^n) = top) (base : Fintype.card V ≤ N) :
    ∃ (out : Bundle) (s : State out u a) (bills : List ℕ),
      Ordered H D init u out s bills ∧
      Bounded φ out.game top u a (overhead a p.A) ∧
      bills.length = n ∧ ∀ bill ∈ bills, bill ≤ perStep H D N a := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at hs
    subst top
    exact ⟨M,init,[],.first,old,rfl,by simp⟩
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    have hu := (available large).1
    rw [pow_succ',pow_mul] at hs
    obtain ⟨mid,s,l,path,done,len,paid⟩ := ih big hs
    obtain ⟨b,e,f⟩ := s.descriptions (available large).2.1 ok.1
    let q := b.round (atScale D ok large s.P) H ok.1 hu (step_size large)
    have t : u^8 ≤ top := (Nat.le_self_pow (by positivity : (8:ℕ)^n ≠ 0) _).trans hs.le
    obtain ⟨_,chain,bound⟩ := q.advance H hu ok.1 s.cover done (enough ok.1) high t base
    refine ⟨q.nextGame H hu,_,q.due H::l,.more path b e f ok large done.sizes,chain,
      by simp [len],?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact bound
    · exact paid j m

theorem ordered_query [Fact (t+1).Prime]
    (F : Eliminate.Formula) (x v : Bits) (k : ℕ)
    (ds : DS14) (ok : p.Fits a)
    (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1)) :
    ∃ (g : Eliminate.Compact F x v k t a (overhead a p.A) z) (bills : List ℕ),
      (∃ (ht : 2 ≤ g.top) (len : (F.input x v k).length ≤ g.top)
        (s : State g.M (2*g.w) a),
        Ordered H D (initial F x v k g.top a ht ok.1 len) (2*g.w) g.M s bills) ∧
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
  obtain ⟨M,s,bills,path,c,len,fee⟩ := stages_ordered H D ok (show minimum p a ≤ 2*w by omega) j
    (initial F x v k _ a ht ha hj)
    (Bounded.start (Eliminate.predicate F x v k) (by omega) hb
      ((Eliminate.Compact.vars F x v k).trans hj)) topSize rfl (Eliminate.Compact.vars F x v k)
  obtain ⟨B⟩ := finish_net (P:=t+1) M _ (s.P.toCompact.ready (by omega)) c.sizes
  refine ⟨⟨M,w,_,B,size,hu,hw,c,topSize,hi,repeat_at ds (by omega) M⟩,bills,⟨ht,hj,s,path⟩,?_⟩
  have jsize : j ≤ (F.input x v k).length^8 := calc
    _ ≤ 2^j := Nat.lt_two_pow_self.le
    _ ≤ 8^j := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(8^j) := Nat.lt_two_pow_self.le
    _ ≤ (2*w)^(8^j) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := topSize
  have h := bills.sum_le_card_nsmul _ fee
  rw [smul_eq_mul,len] at h
  exact h.trans (Nat.mul_le_mul_right _ jsize)

#print axioms ordered_query
end
end FlowShop.Game.Projection.Bundle.Apply.Work

