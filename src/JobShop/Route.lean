import JobShop.Trace
namespace JS.Route
open Finset Overlap
variable {J T : Type} {q D A g R m : ℕ}
abbrev Rec (D A g : ℕ) := Fin D × Fin A × Fin g
abbrev Letter (q R : ℕ) := Σ c : Fin q, Fin (R^c.val)
abbrev Block (D A g q R : ℕ) := Rec D A g × Letter q R

structure System (J T : Type) (D A g q m : ℕ) where
  tag : J → Rec D A g → T
  code : T → Code.OrderOf q
  primary : J → Fin A → Fin m

variable (X : System J T D A g q m)
def rank (r : Rec D A g) := r.1.val*A + r.2.1.val
def idx (r : Rec D A g) := rank r*g+r.2.2.val

theorem pack {a b i j n : ℕ} (hi : i < n) (hj : j < n) :
    a*n+i ≤ b*n+j ↔ a < b ∨ (a=b ∧ i ≤ j) := by
  have lt (x y : ℕ) (h : x < y) : x*n+n ≤ y*n := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rcases lt_trichotomy a b with h|h|h
  · have := lt _ _ h; omega
  · subst a; simp
  · have := lt _ _ h; omega

theorem pack_lt {a b i j n : ℕ} (hi : i < n) (hj : j < n) :
    a*n+i < b*n+j ↔ a < b ∨ (a=b ∧ i < j) := by
  rw [←not_le,pack hj hi];omega

theorem idx_lt (r : Rec D A g) : idx r < D*A*g := by
  have h := Nat.mul_le_mul_right A r.1.isLt
  rw [Nat.succ_mul] at h
  have p : rank r < D*A := (Nat.add_lt_add_left r.2.1.isLt _).trans_le h
  have h' := Nat.mul_le_mul_right g p
  rw [Nat.succ_mul] at h'
  exact (Nat.add_lt_add_left r.2.2.isLt _).trans_le h'

theorem idx_le {r s : Rec D A g} (h : idx r ≤ idx s) :
    rank r ≤ rank s ∧ r.1 ≤ s.1 := by
  have p := (pack r.2.2.isLt s.2.2.isLt).mp h
  have v : rank r ≤ rank s := by omega
  have z := (pack r.2.1.isLt s.2.1.isLt).mp v
  exact ⟨v,by omega⟩

theorem idx_inj : Function.Injective (@idx D A g) := by
  intro r s h
  have a := (pack r.2.2.isLt s.2.2.isLt).mp h.le
  have b := (pack s.2.2.isLt r.2.2.isLt).mp h.ge
  have v := le_antisymm (idx_le h.le).1 (idx_le h.ge).1
  have z := (pack r.2.1.isLt s.2.1.isLt).mp v.le
  have z' := (pack s.2.1.isLt r.2.1.isLt).mp v.ge
  exact Prod.ext (le_antisymm (idx_le h.le).2 (idx_le h.ge).2)
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

variable (j : J) (u v : Block D A g q R)
def pos := X.code (X.tag j u.1) u.2.1
def mach := X.primary j u.1.2.1
def before : Prop := idx u.1 < idx v.1 ∨
  (u.1 = v.1 ∧ (pos X j u < pos X j v ∨
    (u.2.1 = v.2.1 ∧ u.2.2.val < v.2.2.val)))

theorem total : before X j u v ∨ u = v ∨ before X j v u := by
  rcases lt_trichotomy (idx u.1) (idx v.1) with h|h|h
  · exact .inl (.inl h)
  · have e := idx_inj h
    rcases lt_trichotomy (pos X j u) (pos X j v) with l|l|l
    · exact .inl (.inr ⟨e,.inl l⟩)
    · unfold pos at l
      rw [e] at l
      have f := (X.code _).injective l
      rcases lt_trichotomy u.2.2.val v.2.2.val with t|t|t
      · exact .inl (.inr ⟨e,.inr ⟨f,t⟩⟩)
      · right;left
        exact Prod.ext e (by
          rcases u with ⟨_,c,i⟩
          rcases v with ⟨_,d,k⟩
          dsimp at f t ⊢
          subst d;rw [Fin.ext t])
      · exact .inr (.inr (.inr ⟨e.symm,.inr ⟨f.symm,t⟩⟩))
    · exact .inr (.inr (.inr ⟨e.symm,.inl l⟩))
  · exact .inr (.inr (.inl h))

def dur (lap : Bool) (i : Fin m) :=
  if lap = true ∧ i = mach X j u then len R q u.2.1 else 1

theorem powTwo {r : ℕ} (h : R = 2^r) (lap : Bool) (i : Fin m) :
    ∃ z : ℕ, dur X j u lap i = 2^z := by
  unfold dur len
  split
  · exact ⟨r*(q+1-u.2.1.val), by rw [pow_mul,←h]⟩
  · exact ⟨0,by simp⟩

theorem fixed (f : J → Fin m) (h : ∀ a, X.primary j a = f j) (lap : Bool)
    (i : Fin m) (hne : dur X j u lap i ≠ 1) : i = f j := by
  by_contra hn
  simp [dur,mach,h,hn] at hne

abbrev Starts (α J : Type) (D A g q R m : ℕ) :=
  J → Block D A g q R → Bool → Fin m → α

def precedes (b d : Bool) (i l : Fin m) := b < d ∨ (b = d ∧ i < l)

structure Schedule {α : Type} [Semiring α] [PartialOrder α]
    (S : Starts α J D A g q R m) (C : α) : Prop where
  nn : ∀ j u b i, 0 ≤ S j u b i
  done : ∀ j u b i, S j u b i + ↑(dur X j u b i) ≤ C
  chain : ∀ j u v b d i l, (before X j u v ∨ (u = v ∧ precedes b d i l)) →
    S j u b i + ↑(dur X j u b i) ≤ S j v d l
  disjoint : ∀ j k u v b d i, j ≠ k →
    S j u b i + ↑(dur X j u b i) ≤ S k v d i ∨
    S k v d i + ↑(dur X k v d i) ≤ S j u b i

theorem integral {S : Starts ℝ J D A g q R m} {C : ℝ} (h : Schedule X S C) :
    Schedule X (fun j u b i => ⌊S j u b i⌋₊) ⌊C⌋₊ := by
  have fl {a b : ℝ} {l : ℕ} (ha : 0 ≤ a) (h : a+l ≤ b) : ⌊a⌋₊ + l ≤ ⌊b⌋₊ := by
    rw [← Nat.floor_add_natCast ha l]
    exact Nat.floor_mono h
  refine ⟨fun _ _ _ _ => Nat.zero_le _,?_,?_,?_⟩
  · intro j u b i
    simpa using fl (h.nn _ _ _ _) (h.done j u b i)
  · intro j u v b d i l o
    simpa using fl (h.nn _ _ _ _) (h.chain j u v b d i l o)
  · intro j k u v b d i ne
    rcases h.disjoint j k u v b d i ne with a|a
    · left;simpa using fl (h.nn _ _ _ _) a
    · right;simpa using fl (h.nn _ _ _ _) a

theorem repetitions : Fintype.card (Letter q R) = ∑ c : Fin q, R^c.val := by
  simp [Letter,Fintype.card_sigma]
theorem circuits :
    2*Fintype.card (Block D A g q R) = 2*D*A*g*(∑ c : Fin q, R^c.val) := by
  simp only [Block,Rec,Fintype.card_prod,Fintype.card_fin,repetitions];ring
theorem volume : ∑ u : Block D A g q R, len R q u.2.1 = D*A*g*(q*R^(q+1)) := by
  have e : ∑ l : Letter q R, len R q l.1 = q*R^(q+1) := by
    rw [Fintype.sum_sigma]
    simp [work]
  rw [Fintype.sum_prod_type]
  simp only [e,sum_const,card_univ,Rec,Fintype.card_prod,Fintype.card_fin,smul_eq_mul];ring
end JS.Route
