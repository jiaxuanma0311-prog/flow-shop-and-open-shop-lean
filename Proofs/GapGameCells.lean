import GapGameWeights

namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section
variable {M : Bundle} {u b h : ℕ} (r : M.Input u b h)

/-- A single decoder check. The output includes the common answer and
    the digit representation of each queried symbol, before encoding. -/
structure Check (I C : Type) where
  net : M.E → r.R → Net I
  yes : I
  sym : C → I
  digit : r.J → Fin (r.d+1) → ZMod r.q → I
  common : M.S ↪ (C → Bool)
  sound : ∀ e seed z, (net e seed).Accept yes z →
    ∃ a s, r.D.sym e seed a = some s ∧ z ∘ sym = common s ∧
      ∀ j i v, z (digit j i v) = decide (v = r.digits (a j) i)
  complete : ∀ e seed a s, r.D.sym e seed a = some s →
    ∃ z, (net e seed).Accept yes z ∧ z ∘ sym = common s ∧
      ∀ j i v, z (digit j i v) = decide (v = r.digits (a j) i)

namespace Check
variable {r} {I C : Type} (B : Check r I C) (hu : 16 ≤ u)

abbrev Cell (r : M.Input u b h) (I : Type) :=
  Option (I ⊕ (r.J × ZMod r.q × Fin (r.d+2) × ZMod r.q) ⊕
    (r.J × ZMod r.q × Fin (r.d+1) × ZMod r.q × ZMod r.q))

def pin (i : I) : Cell r I := some (.inl i)
def state (j : r.J) (k : ZMod r.q) (i : Fin (r.d+2)) (v : ZMod r.q) : Cell r I :=
  some (.inr (.inl (j,k,i,v)))
def hit (j : r.J) (k : ZMod r.q) (i : Fin (r.d+1)) (s t : ZMod r.q) : Cell r I :=
  some (.inr (.inr (j,k,i,s,t)))

/-- AND both inputs to detect an active transition. For the active
    transition require exactly its successor bit, by a second AND. -/
def machine (e : M.E) (seed : r.R) : Net (Cell r I) where
  band x y z :=
    (∃ l m n, (B.net e seed).band l m n ∧ x = pin l ∧ y = pin m ∧ z = pin n) ∨
    (∃ j k i s t, x = state j k i.castSucc s ∧ y = pin (B.digit j i t) ∧
      z = hit j k i s t) ∨
    (∃ j k i s t v, x = hit j k i s t ∧ y = state j k i.succ v ∧
      z = if v = s + t * r.weight hu i k then hit j k i s t else none)
  bnot x y := ∃ l m, (B.net e seed).bnot l m ∧ x = pin l ∧ y = pin m
  copy x y := ∃ l m, (B.net e seed).copy l m ∧ x = pin l ∧ y = pin m
  one x := (∃ l, (B.net e seed).one l ∧ x = pin l) ∨ ∃ j k, x = state j k 0 0
  zero x := (∃ l, (B.net e seed).zero l ∧ x = pin l) ∨ x = none

theorem restrict {e seed z} (v : (B.machine hu e seed).Accept (pin B.yes) z) :
    (B.net e seed).Accept B.yes (z ∘ pin) :=
  ⟨v.ok,fun i j k d => v.band _ _ _ (Or.inl ⟨i,j,k,d,rfl,rfl,rfl⟩),
    fun i j d => v.bnot _ _ ⟨i,j,d,rfl,rfl⟩,
    fun i j d => v.copy _ _ ⟨i,j,d,rfl,rfl⟩,
    fun i d => v.one _ (Or.inl ⟨i,d,rfl⟩),
    fun i d => v.zero _ (Or.inl ⟨i,d,rfl⟩)⟩

theorem next {e seed z} (v : (B.machine hu e seed).Accept (pin B.yes) z)
    (j k i s t)
    (pre : z (state j k (Fin.castSucc i) s) = true)
    (input : z (pin (B.digit j i t)) = true) (w : ZMod r.q) :
    z (state j k i.succ w) = decide (w = s + t * r.weight hu i k) := by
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

theorem evaluated {e seed z} (v : (B.machine hu e seed).Accept (pin B.yes) z)
    (j k a) (inputs : ∀ i w, z (pin (B.digit j i w)) = decide (w = r.digits a i))
    (w : ZMod r.q) :
    z (state j k (Fin.last (r.d+1)) w) =
      decide (w = ((r.coding hu).code a).eval k) := by
  have path (n : ℕ) (hn : n < r.d+2) :
      z (state j k ⟨n,hn⟩ (r.subtotal hu a k n)) = true := by
    induction n with
    | zero =>
      rw [r.start]
      exact v.one _ (Or.inr ⟨j,k,rfl⟩)
    | succ n ih =>
      let i : Fin (r.d+1) := ⟨n,Nat.lt_of_succ_lt_succ hn⟩
      have eq := B.next hu v j k i (r.subtotal hu a k n) (r.digits a i)
        (ih (by omega)) (by simp [inputs]) (r.subtotal hu a k (n+1))
      refine eq.trans (decide_eq_true (r.add hu a k i))
  let i := Fin.last r.d
  have eq := B.next hu v j k i (r.subtotal hu a k r.d) (r.digits a i)
    (path _ (by omega)) (by simp [inputs]) w
  rw [← r.finish,show r.subtotal hu a k (r.d+1) = _ from r.add hu a k i]
  exact eq

def fill (a : r.J → r.A) (z : I → Bool) : Cell r I → Bool
  | none => false
  | some (.inl i) => z i
  | some (.inr (.inl (j,k,i,v))) => decide (v = r.subtotal hu (a j) k i.val)
  | some (.inr (.inr (j,k,i,s,t))) =>
      decide (s = r.subtotal hu (a j) k i.val) && decide (t = r.digits (a j) i)

theorem populated {e seed z} (ok : (B.net e seed).Accept B.yes z)
    (a : r.J → r.A) (digits : ∀ j i v, z (B.digit j i v) = decide (v = r.digits (a j) i)) :
    (B.machine hu e seed).Accept (pin B.yes) (fill hu a z) := by
  refine ⟨ok.ok,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨l,m,n,h,rfl,rfl,rfl⟩|⟨j,k,i,s,t,rfl,rfl,rfl⟩|⟨j,k,i,s,t,v,rfl,rfl,rfl⟩)
    · exact ok.band _ _ _ h
    · simp [hit,pin,state,fill,digits]
    · by_cases hs : s = r.subtotal hu (a j) k i.val
      · by_cases ht : t = r.digits (a j) i
        · subst s t
          rw [← r.add]
          split <;> rename_i hv <;> simp [hit,state,fill,hv]
        · split <;> simp [hit,fill,ht]
      · split <;> simp [hit,fill,hs]
  · rintro _ _ ⟨l,m,h,rfl,rfl⟩
    exact ok.bnot _ _ h
  · rintro _ _ ⟨l,m,h,rfl,rfl⟩
    exact ok.copy _ _ h
  · rintro _ (⟨l,h,rfl⟩|⟨j,k,rfl⟩)
    · exact ok.one _ h
    · simp [state,fill,r.start]
  · rintro _ (⟨l,h,rfl⟩|rfl)
    · exact ok.zero _ h
    · rfl

def onehot (K : Type) [DecidableEq K] : K ↪ (K → Bool) where
  toFun x := fun i => decide (i = x)
  inj' x y e := of_decide_eq_true (by rw [← show decide (x=x) = decide (x=y) from congrFun e x]; simp)

def row : Rows r hu (Cell r I) C (ZMod r.q) where
  net := B.machine hu
  yes := pin B.yes
  sym := pin ∘ B.sym
  ref j k := state j k (Fin.last (r.d+1))
  common := B.common
  letter := onehot _
  sound e seed z ok := by
    obtain ⟨a,s,h,co,d⟩ := B.sound e seed (z ∘ pin) (B.restrict hu ok)
    exact ⟨a,s,h,co,fun j k => funext fun w => B.evaluated hu ok j k (a j) (d j) w⟩
  complete e seed a s h := by
    obtain ⟨z,ok,co,d⟩ := B.complete e seed a s h
    refine ⟨fill hu a z,B.populated hu ok a d,co,?_⟩
    intro j k
    funext w
    change decide (w = r.subtotal hu (a j) k (r.d+1)) = decide (w = ((r.coding hu).code (a j)).eval k)
    rw [r.finish]

#print axioms row

end Check
end
end FlowShop.Game.Projection.Bundle
