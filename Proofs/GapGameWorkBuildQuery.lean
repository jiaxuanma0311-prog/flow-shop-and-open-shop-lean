import GapGameWorkBuildStep

namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open Classical SharpFlow.Advice SharpFlow.Advice.Eliminate.Literature
noncomputable section
set_option synthInstance.maxSize 6000
set_option maxRecDepth 4000
set_option maxHeartbeats 2500000
variable {M : Bundle} {u a t z top N : ℕ} {V : Type} [Fintype V]
    {φ : (V → Bool) → Bool} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)

def perStep (N a : ℕ) :=
  let m := cap N a (overhead a p.A)
  allowance H D.constant D.exponent m + 5*m^2

def total (N a : ℕ) := N^8 * perStep H D N a

theorem polynomial_total (a : ℕ) :
    ∃ R : Polynomial ℕ, ∀ N, total H D N a = R.eval N := by
  obtain ⟨R,r⟩ := polynomial H D.constant D.exponent a (overhead a p.A)
  let A := (Polynomial.X + 1 : Polynomial ℕ)^(1+8*(overhead a p.A)+240*a)
  refine ⟨R + Polynomial.X^8*(Polynomial.C (5:ℕ)*A^2),fun N => ?_⟩
  simp only [total,perStep,A,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,←r,envelope,Nat.mul_add]
  rfl


/-- A semantic view of the two physical code tables and all the
    true gate cells. No NAND list or postprocessing circuit is supplied.
    This view alone is not an implementation of gate membership. -/
def view {j : ℕ} (s : State M j a) (letters : Index M.S) : Data s :=
  ⟨letters,Classical.typeDecidableEq _,fun x t => decide (s.P.toCompact.entry x t),
    fun _ _ => decide_eq_true_iff⟩

theorem unique {j : ℕ} {s : State M j a} {letters : Index M.S} (b : Data s)
    (eq : b.letters = letters) : b = view s letters := by
  rcases b with ⟨e,t,z,hz⟩
  change e = letters at eq
  subst letters
  have eqT : t = Classical.typeDecidableEq M.S := Subsingleton.elim _ _
  subst t
  have ans : z = (fun x t => decide (s.P.toCompact.entry x t)) := by
    funext x t
    exact Bool.eq_iff_iff.mpr ((hz x t).trans decide_eq_true_iff.symm)
  subst z
  rfl

def physical {n A : ℕ} (E : Deck n A) (num : E.S ≃ Fin (Fintype.card E.S)) : Key E num :=
  ⟨Raw.encoding E num,rfl⟩

def alphabet {j h C k : ℕ} (q : Round M j a h C k) (hu : 16 ≤ j) :
    Index (q.nextGame H hu).S := Index.field q.r.q

/-- The alphabet order is the preceding field order, starting with
    false and true. All NAND descriptions and recoded local checks
    are generated from the displayed data at each step. -/
inductive Generated (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)
    {a : ℕ} {root : Bundle} {top : ℕ} (start : State root top a) (init : Index root.S) :
    (u : ℕ) → (M : Bundle) → State M u a → Index M.S → List ℕ → Prop where
  | first : Generated H D start init top root start init []
  | more {u : ℕ} {M : Bundle} {l : List ℕ} {s : State M (u^8) a} {J : Index M.S}
      (prev : Generated H D start init (u^8) M s J l)
      (ok : p.Fits a) (large : minimum p a ≤ u) (old : M.game.LocalSizes (u^8) a) :
      Generated H D start init u _
        ((view s J).carry (atScale D ok large s.P) (physical (atScale D ok large s.P).D (atScale D ok large s.P).number) H ok.1 (available large).1 (step_size large) old)
        (alphabet H ((view s J).round (atScale D ok large s.P) (physical (atScale D ok large s.P).D (atScale D ok large s.P).number) H ok.1 (available large).1 (step_size large)) (available large).1)
        ((((view s J).round (atScale D ok large s.P) (physical (atScale D ok large s.P).D (atScale D ok large s.P).number) H ok.1 (available large).1 (step_size large)).due H + (view s J).volume) :: l)

theorem stages_generated (ok : p.Fits a) (large : minimum p a ≤ u) (n : ℕ)
    (init : State M top a) (symbols : Index M.S) (old : Bounded φ M.game top top a (overhead a p.A))
    (high : top ≤ N^8) (hs : u^(8^n) = top) (base : Fintype.card V ≤ N) :
    ∃ (out : Bundle) (s : State out u a) (J : Index out.S) (bills : List ℕ),
      Generated H D init symbols u out s J bills ∧
      Bounded φ out.game top u a (overhead a p.A) ∧
      bills.length = n ∧ ∀ bill ∈ bills, bill ≤ perStep H D N a := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at hs
    subst top
    exact ⟨M,init,symbols,[],.first,old,rfl,by simp⟩
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    have hu := (available large).1
    rw [pow_succ',pow_mul] at hs
    obtain ⟨mid,s,J,l,path,done,len,paid⟩ := ih big hs
    let b := view s J
    let E := atScale D ok large s.P
    let key := physical E.D E.number
    let q := b.round E key H ok.1 hu (step_size large)
    have t : u^8 ≤ top := (Nat.le_self_pow (by positivity : (8:ℕ)^n ≠ 0) _).trans hs.le
    obtain ⟨chain,bound⟩ := b.advance E key H ok.1 hu (step_size large) done high t base
    refine ⟨q.nextGame H hu,_,alphabet H q hu,(q.due H+b.volume)::l,.more path ok large done.sizes,chain,
      by simp [len],?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact bound
    · exact paid j m

theorem generated_query [Fact (t+1).Prime]
    (F : Eliminate.Formula) (x v : Bits) (k : ℕ)
    (ds : DS14) (ok : p.Fits a)
    (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ t+1)
    (lo : t+1 ≤ (F.input x v k).length) (hi : (F.input x v k).length ≤ 2^(t+1)) :
    ∃ (g : Eliminate.Compact F x v k t a (overhead a p.A) z) (bills : List ℕ),
      (∃ (ht : 2 ≤ g.top) (len : (F.input x v k).length ≤ g.top)
        (s : State g.M (2*g.w) a) (J : Index g.M.S),
        Generated H D (initial F x v k g.top a ht ok.1 len) Index.bool (2*g.w) g.M s J bills) ∧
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
  obtain ⟨M,s,J,bills,path,c,len,fee⟩ := stages_generated H D ok (show minimum p a ≤ 2*w by omega) j
    (initial F x v k _ a ht ha hj) Index.bool
    (Bounded.start (Eliminate.predicate F x v k) (by omega) hb
      ((Eliminate.Compact.vars F x v k).trans hj)) topSize rfl (Eliminate.Compact.vars F x v k)
  obtain ⟨B⟩ := finish_net (P:=t+1) M _ (s.P.toCompact.ready (by omega)) c.sizes
  refine ⟨⟨M,w,_,B,size,hu,hw,c,topSize,hi,repeat_at ds (by omega) M⟩,bills,⟨ht,hj,s,J,path⟩,?_⟩
  have jsize : j ≤ (F.input x v k).length^8 := calc
    _ ≤ 2^j := Nat.lt_two_pow_self.le
    _ ≤ 8^j := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(8^j) := Nat.lt_two_pow_self.le
    _ ≤ (2*w)^(8^j) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := topSize
  have h := bills.sum_le_card_nsmul _ fee
  rw [smul_eq_mul,len] at h
  exact h.trans (Nat.mul_le_mul_right _ jsize)

#print axioms generated_query
end
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
