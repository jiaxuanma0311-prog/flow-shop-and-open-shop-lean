import GapGameSource

namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section

variable {M : Bundle} {u b h : ℕ} (r : M.Input u b h)
structure Binary (I C : Type) (w : ℕ) where
  net : M.E → r.R → Net I
  yes : I
  sym : C → I
  bit : r.J → Fin (r.d+1) → Fin w → I
  tag : ZMod r.q ↪ (Fin w → Bool)
  common : M.S ↪ (C → Bool)
  sound : ∀ e seed z, (net e seed).Accept yes z →
    ∃ a s, r.D.sym e seed a = some s ∧ z ∘ sym = common s ∧
      ∀ j i, z ∘ bit j i = tag (r.digits (a j) i)
  complete : ∀ e seed a s, r.D.sym e seed a = some s →
    ∃ z, (net e seed).Accept yes z ∧ z ∘ sym = common s ∧
      ∀ j i, z ∘ bit j i = tag (r.digits (a j) i)

namespace Binary
variable {r} {I C : Type} {w : ℕ} (D : Binary r I C w)
abbrev Area (r : M.Input u b h) (I : Type) (w : ℕ) :=
  I ⊕ (r.J × Fin (r.d+1) × Fin w) ⊕ (r.J × Fin (r.d+1) × ZMod r.q × Fin (w+1))
def pos (i : I) : Area r I w := .inl i
def neg (j : r.J) (i : Fin (r.d+1)) (l : Fin w) : Area r I w := .inr (.inl (j,i,l))
def eqn (j : r.J) (i : Fin (r.d+1)) (v : ZMod r.q) (l : Fin (w+1)) : Area r I w :=
  .inr (.inr (j,i,v,l))
def lit (j : r.J) (i : Fin (r.d+1)) (v : ZMod r.q) (l : Fin w) : Area r I w :=
  if D.tag v l then pos (D.bit j i l) else neg j i l

def net' (e : M.E) (seed : r.R) : Net (Area r I w) where
  band x y z :=
    (∃ l m n, (D.net e seed).band l m n ∧ x = pos l ∧ y = pos m ∧ z = pos n) ∨
    (∃ j i v, ∃ l : Fin w, x = eqn j i v l.castSucc ∧
      y = D.lit j i v l ∧ z = eqn j i v l.succ)
  bnot x y := (∃ l m, (D.net e seed).bnot l m ∧ x = pos l ∧ y = pos m) ∨
    (∃ j i l, x = pos (D.bit j i l) ∧ y = neg j i l)
  copy x y := ∃ l m, (D.net e seed).copy l m ∧ x = pos l ∧ y = pos m
  one x := (∃ l, (D.net e seed).one l ∧ x = pos l) ∨ ∃ j i v, x = eqn j i v 0
  zero x := ∃ l, (D.net e seed).zero l ∧ x = pos l

theorem restrict {e seed z} (h : (D.net' e seed).Accept (pos D.yes) z) :
    (D.net e seed).Accept D.yes (z ∘ pos) :=
  ⟨h.ok,fun i j k d => h.band _ _ _ (Or.inl ⟨i,j,k,d,rfl,rfl,rfl⟩),
    fun i j d => h.bnot _ _ (Or.inl ⟨i,j,d,rfl,rfl⟩),
    fun i j d => h.copy _ _ ⟨i,j,d,rfl,rfl⟩,
    fun i d => h.one _ (Or.inl ⟨i,d,rfl⟩),
    fun i d => h.zero _ ⟨i,d,rfl⟩⟩

theorem test {e seed z} (h : (D.net' e seed).Accept (pos D.yes) z) (j i v x)
    (hd : (z ∘ pos) ∘ D.bit j i = D.tag x) :
    z (eqn j i v (Fin.last w)) = decide (v = x) := by
  have all (n : ℕ) (hn : n < w+1) :
      z (eqn j i v ⟨n,hn⟩) = true ↔ ∀ l : Fin w, l.val < n → D.tag v l = D.tag x l := by
    induction n with
    | zero =>
      exact iff_of_true (h.one _ (Or.inr ⟨j,i,v,rfl⟩)) (fun _ f => by omega)
    | succ n ih =>
      let l : Fin w := ⟨n,Nat.lt_of_succ_lt_succ hn⟩
      have step := h.band _ _ _ (Or.inr ⟨j,i,v,l,rfl,rfl,rfl⟩)
      have bit : z (pos (D.bit j i l)) = D.tag x l := congrFun hd l
      have matchBit : z (D.lit j i v l) = true ↔ D.tag v l = D.tag x l := by
        have inv := h.bnot _ _ (Or.inr ⟨j,i,l,rfl,rfl⟩)
        unfold lit
        cases eq : D.tag v l <;> cases rhs : D.tag x l <;> simp [inv,bit,rhs]
      change z (eqn j i v l.succ) = true ↔ _
      rw [step,Bool.and_eq_true,matchBit]
      have rec' := ih (by omega)
      change z (eqn j i v l.castSucc) = true ↔ _ at rec'
      rw [rec']
      constructor
      · intro both k hk
        by_cases c : k.val < n
        · exact both.1 k c
        · have : k = l := Fin.ext (by dsimp [l]; omega)
          exact this.symm ▸ both.2
      · intro h'
        exact ⟨fun k hk => h' k (by omega),h' l (by dsimp [l]; omega)⟩
  have t := all w (by omega)
  by_cases eq : v = x
  · exact (t.mpr (fun _ _ => by rw [eq])).trans (decide_eq_true eq).symm
  · have no : z (eqn j i v (Fin.last w)) ≠ true :=
      fun yes => eq (D.tag.injective (funext fun l => t.mp yes l l.isLt))
    rw [Bool.eq_false_iff.mpr no,decide_eq_false eq]

def acc (z : I → Bool) (j : r.J) (i : Fin (r.d+1)) (v : ZMod r.q) : ℕ → Bool
  | 0 => true
  | n+1 => if h : n < w then acc z j i v n &&
      (if D.tag v ⟨n,h⟩ then z (D.bit j i ⟨n,h⟩) else !z (D.bit j i ⟨n,h⟩)) else false
def fill (z : I → Bool) : Area r I w → Bool
  | .inl i => z i
  | .inr (.inl (j,i,l)) => !z (D.bit j i l)
  | .inr (.inr (j,i,v,l)) => D.acc z j i v l.val

theorem populated {e seed z} (h : (D.net e seed).Accept D.yes z) :
    (D.net' e seed).Accept (pos D.yes) (D.fill z) := by
  refine ⟨h.ok,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨l,m,n,h',rfl,rfl,rfl⟩|⟨j,i,v,l,rfl,rfl,rfl⟩)
    · exact h.band _ _ _ h'
    · simp only [eqn,fill,Fin.val_succ,Fin.coe_castSucc,acc,dif_pos l.isLt,lit]
      split <;> rfl
  · rintro _ _ (⟨l,m,h',rfl,rfl⟩|⟨j,i,l,rfl,rfl⟩)
    · exact h.bnot _ _ h'
    · rfl
  · rintro _ _ ⟨l,m,h',rfl,rfl⟩
    exact h.copy _ _ h'
  · rintro _ (⟨l,h',rfl⟩|⟨j,i,v,rfl⟩)
    · exact h.one _ h'
    · rfl
  · rintro _ ⟨l,h',rfl⟩
    exact h.zero _ h'

def toCheck : Check r (Area r I w) C where
  net := D.net'
  yes := pos D.yes
  sym := pos ∘ D.sym
  digit j i v := eqn j i v (Fin.last w)
  common := D.common
  sound e seed z ok := by
    obtain ⟨a,s,h,co,d⟩ := D.sound e seed (z ∘ pos) (D.restrict ok)
    exact ⟨a,s,h,co,fun j i v => D.test ok j i v (r.digits (a j) i) (d j i)⟩
  complete e seed a s h := by
    obtain ⟨z,ok,co,d⟩ := D.complete e seed a s h
    exact ⟨D.fill z,D.populated ok,co,fun j i v =>
      D.test (D.populated ok) j i v (r.digits (a j) i) (d j i)⟩

#print axioms toCheck
end Binary
end
end FlowShop.Game.Projection.Bundle
