import JobShop.BoolMeeting
import JobShop.Route

/-! The two variants of primary-machine assignment.
    The rotation proof constructs an explicit length-preserving bijection
    between the visits of any two job--machine pairs. -/

namespace JS.BoolSys
noncomputable section
open JS.Route
open scoped Classical
variable {T : Type} {m g q D R : ℕ} [NeZero m]

def passSplit (m g : ℕ) : Fin (m*g) ≃ Fin g × Fin m :=
  (finCongr (Nat.mul_comm m g)).trans finProdFinEquiv.symm

omit [NeZero m] in
theorem split_val (a : Fin (m*g)) : ((passSplit m g a).2).val = a.val % m := rfl

def primary (rot : Bool) (j : Job m g) (a : Fin (m*g)) : Fin m :=
  if rot then j.1 + (passSplit m g a).2 else j.1

omit [NeZero m] in
theorem primary_ne (rot : Bool) {x y : Job m g} (h : x.1 ≠ y.1) (a : Fin (m*g)) :
    primary rot x a ≠ primary rot y a := by
  cases rot
  · exact h
  · exact fun e => h (add_right_cancel (show x.1 + (passSplit m g a).2 =
      y.1 + (passSplit m g a).2 from e))

omit [NeZero m] in
theorem primary_at (rot : Bool) {i j : Fin m} (h : i ≠ j)
    (s : Meeting g) (a : Fin (m*g)) :
    primary rot (participant s i) a ≠ primary rot (participant s j) a :=
  primary_ne rot h a

def variant (rot : Bool) (tag : Job m g → Rec D (m*g) g → T)
    (code : T → JS.Code.OrderOf q) : System (Job m g) T D (m*g) g q m :=
  ⟨tag,code,primary rot⟩

variable (X : System (Job m g) T D (m*g) g q m)

omit [NeZero m] in
theorem fixed_nonunit (h : X.primary = primary false)
    (j : Job m g) (u : Block D (m*g) g q R) (lap : Bool) (i : Fin m)
    (hne : dur X j u lap i ≠ 1) : i = j.1 :=
  JS.Route.fixed X j u Prod.fst (by intro a; rw [h]; rfl) lap i hne

def shiftPass (δ : Fin m) : Equiv.Perm (Fin (m*g)) :=
  (passSplit m g).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.addRight δ)).trans
    (passSplit m g).symm)

theorem shiftPass_snd (δ : Fin m) (a : Fin (m*g)) :
    (passSplit m g (shiftPass δ a)).2 = (passSplit m g a).2 + δ := by
  simp [shiftPass]

def shiftBlock (δ : Fin m) : Equiv.Perm (Block D (m*g) g q R) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (shiftPass δ) (Equiv.refl _))) (Equiv.refl _)

theorem shifted_primary (x y : Job m g) (i l : Fin m) (a : Fin (m*g)) :
    i = primary true x a ↔
      l = primary true y (shiftPass ((l-y.1)-(i-x.1)) a) := by
  simp only [primary, ↓reduceIte, shiftPass_snd]
  generalize (passSplit m g a).2 = r
  have he : y.1 + (r + ((l-y.1)-(i-x.1))) = l + (x.1 + r - i) := by abel
  rw [he]
  constructor
  · intro hi
    rw [← hi, sub_self, add_zero]
  · intro hl
    have hz : x.1 + r - i = 0 := add_left_cancel (hl.symm.trans (add_zero _).symm)
    exact (sub_eq_zero.mp hz).symm

theorem shifted_dur (h : X.primary = primary true) (x y : Job m g) (i l : Fin m)
    (u : Block D (m*g) g q R) (b : Bool) :
    dur X x u b i = dur X y (shiftBlock ((l-y.1)-(i-x.1)) u) b l := by
  unfold dur mach
  simp only [h, shifted_primary x y i l u.1.2.1]
  rfl

theorem same_multiset (h : X.primary = primary true) (x y : Job m g) (i l : Fin m)
    (R : ℕ) :
    ∃ e : Equiv.Perm (Block D (m*g) g q R × Bool),
      ∀ u, dur X x u.1 u.2 i = dur X y (e u).1 (e u).2 l :=
  ⟨Equiv.prodCongr (shiftBlock ((l-y.1)-(i-x.1))) (Equiv.refl _),
    fun u => shifted_dur X h x y i l u.1 u.2⟩

theorem same_multiplicity (h : X.primary = primary true) (x y : Job m g) (i l : Fin m)
    (R t : ℕ) :
    Fintype.card {u : Block D (m*g) g q R × Bool // dur X x u.1 u.2 i = t} =
    Fintype.card {u : Block D (m*g) g q R × Bool // dur X y u.1 u.2 l = t} := by
  obtain ⟨e,he⟩ := same_multiset X h x y i l R
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun u => by rw [he u]))

end
end JS.BoolSys


