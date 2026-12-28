import GapGameWorkBuildWeights
namespace FlowShop.Game.Projection.Bundle.Check
variable {M : Bundle} {u b h : ℕ} {r : M.Input u b h}
variable {I C : Type} (B : Check r I C) (hu : 16 ≤ u)

/-- Same automaton as Check.machine with an explicit Lagrange table.
    Since unused input coordinates need not constrain every transition,
    correctness is proved on the new machine itself. -/
def machineDirect (e : M.E) (seed : r.R) : Net (Cell r I) where
  band x y z :=
    (∃ l m n, (B.net e seed).band l m n ∧ x = pin l ∧ y = pin m ∧ z = pin n) ∨
    (∃ j k i s t, x = state j k i.castSucc s ∧ y = pin (B.digit j i t) ∧
      z = hit j k i s t) ∨
    (∃ j k i s t v, x = hit j k i s t ∧ y = state j k i.succ v ∧
      z = if v = s + t * r.direct hu i k then hit j k i s t else none)
  bnot x y := ∃ l m, (B.net e seed).bnot l m ∧ x = pin l ∧ y = pin m
  copy x y := ∃ l m, (B.net e seed).copy l m ∧ x = pin l ∧ y = pin m
  one x := (∃ l, (B.net e seed).one l ∧ x = pin l) ∨ ∃ j k, x = state j k 0 0
  zero x := (∃ l, (B.net e seed).zero l ∧ x = pin l) ∨ x = none

theorem restrictDirect {e seed z} (v : (B.machineDirect hu e seed).Accept (pin B.yes) z) :
    (B.net e seed).Accept B.yes (z ∘ pin) :=
  ⟨v.ok,fun i j k d => v.band _ _ _ (Or.inl ⟨i,j,k,d,rfl,rfl,rfl⟩),
    fun i j d => v.bnot _ _ ⟨i,j,d,rfl,rfl⟩,
    fun i j d => v.copy _ _ ⟨i,j,d,rfl,rfl⟩,
    fun i d => v.one _ (Or.inl ⟨i,d,rfl⟩),
    fun i d => v.zero _ (Or.inl ⟨i,d,rfl⟩)⟩

theorem nextDirect {e seed z} (v : (B.machineDirect hu e seed).Accept (pin B.yes) z)
    (j k i s t)
    (pre : z (state j k (Fin.castSucc i) s) = true)
    (input : z (pin (B.digit j i t)) = true) (w : ZMod r.q) :
    z (state j k i.succ w) = decide (w = s + t * r.direct hu i k) := by
  have trig := v.band _ _ _ (Or.inr (Or.inl ⟨j,k,i,s,t,rfl,rfl,rfl⟩))
  rw [pre,input,Bool.true_and] at trig
  have read := v.band _ _ _ (Or.inr (Or.inr ⟨j,k,i,s,t,w,rfl,rfl,rfl⟩))
  rw [trig,Bool.true_and] at read
  split at read
  · rename_i h
    rw [trig] at read
    exact read.symm.trans (decide_eq_true h).symm
  · rename_i h
    rw [v.zero none (Or.inr rfl)] at read
    rw [← read,decide_eq_false h]

theorem evaluatedDirect {e seed z} (v : (B.machineDirect hu e seed).Accept (pin B.yes) z)
    (j k a) (inputs : ∀ i w, z (pin (B.digit j i w)) = decide (w = r.digits a i))
    (w : ZMod r.q) :
    z (state j k (Fin.last (r.d+1)) w) =
      decide (w = ((r.coding hu).code a).eval k) := by
  have path (n : ℕ) (hn : n < r.d+2) :
      z (state j k ⟨n,hn⟩ (r.running hu a k n)) = true := by
    induction n with
    | zero =>
      rw [r.start_direct]
      exact v.one _ (Or.inr ⟨j,k,rfl⟩)
    | succ n ih =>
      let i : Fin (r.d+1) := ⟨n,Nat.lt_of_succ_lt_succ hn⟩
      have eq := B.nextDirect hu v j k i (r.running hu a k n) (r.digits a i)
        (ih (by omega)) (by simp [inputs]) (r.running hu a k (n+1))
      refine eq.trans (decide_eq_true (r.add_direct hu a k i))
  let i := Fin.last r.d
  have eq := B.nextDirect hu v j k i (r.running hu a k r.d) (r.digits a i)
    (path _ (by omega)) (by simp [inputs]) w
  rw [← r.finish_direct,show r.running hu a k (r.d+1) = _ from r.add_direct hu a k i]
  exact eq

def fillDirect (a : r.J → r.A) (z : I → Bool) : Cell r I → Bool
  | none => false
  | some (.inl i) => z i
  | some (.inr (.inl (j,k,i,v))) => decide (v = r.running hu (a j) k i.val)
  | some (.inr (.inr (j,k,i,s,t))) =>
      decide (s = r.running hu (a j) k i.val) && decide (t = r.digits (a j) i)

theorem populatedDirect {e seed z} (ok : (B.net e seed).Accept B.yes z)
    (a : r.J → r.A) (digits : ∀ j i v, z (B.digit j i v) = decide (v = r.digits (a j) i)) :
    (B.machineDirect hu e seed).Accept (pin B.yes) (fillDirect hu a z) := by
  refine ⟨ok.ok,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨l,m,n,h,rfl,rfl,rfl⟩|⟨j,k,i,s,t,rfl,rfl,rfl⟩|⟨j,k,i,s,t,v,rfl,rfl,rfl⟩)
    · exact ok.band _ _ _ h
    · simp [hit,pin,state,fillDirect,digits]
    · by_cases hs : s = r.running hu (a j) k i.val
      · by_cases ht : t = r.digits (a j) i
        · subst s t
          rw [← r.add_direct]
          split <;> rename_i hv <;> simp [hit,state,fillDirect,hv]
        · split <;> simp [hit,fillDirect,ht]
      · split <;> simp [hit,fillDirect,hs]
  · rintro _ _ ⟨l,m,h,rfl,rfl⟩
    exact ok.bnot _ _ h
  · rintro _ _ ⟨l,m,h,rfl,rfl⟩
    exact ok.copy _ _ h
  · rintro _ (⟨l,h,rfl⟩|⟨j,k,rfl⟩)
    · exact ok.one _ h
    · simp [state,fillDirect,r.start_direct]
  · rintro _ (⟨l,h,rfl⟩|rfl)
    · exact ok.zero _ h
    · rfl

def rowDirect : Rows r hu (Cell r I) C (ZMod r.q) where
  net := B.machineDirect hu
  yes := pin B.yes
  sym := pin ∘ B.sym
  ref j k := state j k (Fin.last (r.d+1))
  common := B.common
  letter := onehot _
  sound e seed z ok := by
    obtain ⟨a,s,h,co,d⟩ := B.sound e seed (z ∘ pin) (B.restrictDirect hu ok)
    exact ⟨a,s,h,co,fun j k => funext fun w => B.evaluatedDirect hu ok j k (a j) (d j) w⟩
  complete e seed a s h := by
    obtain ⟨z,ok,co,d⟩ := B.complete e seed a s h
    refine ⟨fillDirect hu a z,B.populatedDirect hu ok a d,co,?_⟩
    intro j k
    funext w
    change decide (w = r.running hu (a j) k (r.d+1)) = decide (w = ((r.coding hu).code (a j)).eval k)
    rw [r.finish_direct]

#print axioms rowDirect

end FlowShop.Game.Projection.Bundle.Check
