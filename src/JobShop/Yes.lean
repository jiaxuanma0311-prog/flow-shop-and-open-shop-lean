import JobShop.Route
namespace JS.Route
open Finset Overlap
variable {J T : Type} {q D A g R m : ℕ}
variable (X : System J T D A g q m)
variable (G : J → Rec D A g → ℕ)
def width (m R q : ℕ) (c : Fin q) := len R q c + 3*(m*m)
def span (m R q : ℕ) := ∑ c : Fin q, R^c.val * width m R q c

def inner (p : Fin m) (d : ℕ) (b : Bool) (i : Fin m) :=
  if b then
    if i < p then m*m+p.val*m+i.val
    else if i = p then 2*(m*m)
    else 2*(m*m)+d+p.val*m+i.val
  else p.val*m+i.val

def time (p : Fin m) (d : ℕ) (b : Bool) (i : Fin m) := if b=true ∧ i=p then d else 1

theorem small (p i : Fin m) : p.val*m+i.val < m*m := by
  have a := Nat.mul_le_mul_right m p.isLt
  rw [Nat.succ_mul] at a
  exact (Nat.add_lt_add_left i.isLt _).trans_le a

theorem inner_bound (p i : Fin m) (d : ℕ) (b : Bool) :
    inner p d b i + time p d b i ≤ d+3*(m*m) := by
  have a := small p i
  cases b <;> simp [inner,time] <;> (try split_ifs) <;> omega

theorem inner_chain (p i l : Fin m) (n : ℕ) (b d : Bool) (h : precedes b d i l) :
    inner p n b i + time p n b i ≤ inner p n d l := by
  have a := small p i
  have z := small p l
  rcases h with h|⟨rfl,h⟩
  · have e : b = false ∧ d = true := by cases b <;> cases d <;> simp_all <;> exact (by decide : ¬true < false) h
    rw [e.1,e.2]
    simp [inner,time];split_ifs <;> omega
  · cases b <;> simp [inner,time] <;> (try split_ifs) <;> omega

theorem inner_disjoint (p r i : Fin m) (n : ℕ) (b d : Bool) (h : p ≠ r) :
    inner p n b i + time p n b i ≤ inner r n d i ∨
    inner r n d i + time r n d i ≤ inner p n b i := by
  have a := small p i
  have z := small r i
  have ne : p.val*m+i.val ≠ r.val*m+i.val := by
    intro e
    have h1 := (pack i.isLt i.isLt).mp e.le
    have h2 := (pack i.isLt i.isLt).mp e.ge
    omega
  cases b <;> cases d <;> simp [inner,time] <;> (try split_ifs) <;> omega

def prior (p : Code.OrderOf q) (c : Fin q) := univ.filter fun i => p i < p c
def offset (p : Code.OrderOf q) (m : ℕ) (l : Letter q R) :=
  (∑ c ∈ prior p l.1, R^c.val * width m R q c) + l.2.val * width m R q l.1

theorem offset_le (p : Code.OrderOf q) (l : Letter q R) (s : Finset (Fin q))
    (sub : prior p l.1 ⊆ s) (mem : l.1 ∈ s) :
    offset p m l + width m R q l.1 ≤ ∑ c ∈ s, R^c.val * width m R q c := by
  have h := Nat.mul_le_mul_right (width m R q l.1) l.2.isLt
  rw [Nat.succ_mul] at h
  have h' := sum_le_sum_of_subset (f:=fun c : Fin q => R^c.val * width m R q c)
    (show insert l.1 (prior p l.1) ⊆ s from insert_subset mem sub)
  rw [sum_insert (by simp [prior])] at h'
  unfold offset
  dsimp only at h'
  omega

theorem offset_chain (p : Code.OrderOf q) (l v : Letter q R)
    (h : p l.1 < p v.1 ∨ (l.1 = v.1 ∧ l.2.val < v.2.val)) :
    offset p m l + width m R q l.1 ≤ offset p m v := by
  rcases h with h|⟨e,h⟩
  · apply le_trans (offset_le p l (prior p v.1) ?_ (mem_filter.mpr ⟨mem_univ _,h⟩))
      (Nat.le_add_right _ _)
    exact fun _ hx => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 h⟩
  · have z := Nat.mul_le_mul_right (width m R q v.1) h
    rw [Nat.succ_mul] at z
    unfold offset
    simp only [e];omega

variable (j : J) (u : Block D A g q R)
def base := G j u.1 * span m R q + offset (X.code (X.tag j u.1)) m u.2
def yesStart (b : Bool) (i : Fin m) :=
  base X G j u + inner (mach X j u) (len R q u.2.1) b i

theorem ends_epoch :
    base X G j u + width m R q u.2.1 ≤ (G j u.1+1)*span m R q := by
  have h := offset_le (m:=m) (X.code (X.tag j u.1)) u.2 univ (subset_univ _) (mem_univ _)
  rw [Nat.succ_mul,base,add_assoc]
  exact Nat.add_le_add_left h _

theorem ends_block (b : Bool) (i : Fin m) :
    yesStart X G j u b i + dur X j u b i ≤ base X G j u + width m R q u.2.1 := by
  rw [yesStart,add_assoc]
  exact Nat.add_le_add_left (inner_bound _ _ _ _) _

theorem yes {n : ℕ}
    (rangeG : ∀ j r, G j r < n)
    (mono : ∀ j a b, idx a < idx b → G j a < G j b)
    (sync : ∀ j k a b, G j a = G k b → X.tag j a = X.tag k b)
    (distinct : ∀ j k a b, j ≠ k → G j a = G k b → X.primary j a.2.1 ≠ X.primary k b.2.1) :
    Schedule X (R:=R) (yesStart X G) (n * span m R q) := by
  have early (j k : J) (u v : Block D A g q R) (b d : Bool) (i l : Fin m)
      (e : G j u.1 < G k v.1) :
      yesStart X G j u b i + dur X j u b i ≤ yesStart X G k v d l :=
    (ends_block X G j u b i).trans ((ends_epoch X G j u).trans
      ((Nat.mul_le_mul_right _ e).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have mid (j k : J) (u v : Block D A g q R) (b d : Bool) (i l : Fin m)
      (e : G j u.1 = G k v.1)
      (o : pos X j u < pos X k v ∨ (u.2.1=v.2.1 ∧ u.2.2.val < v.2.2.val)) :
      yesStart X G j u b i + dur X j u b i ≤ yesStart X G k v d l := by
    have he := sync _ _ _ _ e
    unfold pos at o
    rw [he] at o
    apply (ends_block X G j u b i).trans
    apply le_trans _ (Nat.le_add_right (base X G k v) _)
    rw [base,base,e,he,add_assoc]
    exact Nat.add_le_add_left (offset_chain _ _ _ o) _
  refine ⟨fun _ _ _ _ => Nat.zero_le _,?_,?_,?_⟩
  · intro j u b i
    exact (ends_block X G j u b i).trans ((ends_epoch X G j u).trans (Nat.mul_le_mul_right _ (rangeG j u.1)))
  · intro j u v b d i l h
    rcases h with (o|⟨eq,o⟩)|⟨rfl,o⟩
    · exact early _ _ _ _ _ _ _ _ (mono j _ _ o)
    · exact mid _ _ _ _ _ _ _ _ (congrArg (G j) eq) o
    · simp only [yesStart,add_assoc,Nat.cast_id]
      exact Nat.add_le_add_left (inner_chain _ _ _ _ _ _ o) _
  · intro j k u v b d i hn
    simp only [Nat.cast_id]
    rcases lt_trichotomy (G j u.1) (G k v.1) with l|e|l
    · exact .inl (early _ _ _ _ _ _ _ _ l)
    · have he := sync _ _ _ _ e
      rcases lt_trichotomy (pos X j u) (pos X k v) with l|l|l
      · exact .inl (mid _ _ _ _ _ _ _ _ e (.inl l))
      · unfold pos at l
        rw [he] at l
        have f := (X.code _).injective l
        rcases lt_trichotomy u.2.2.val v.2.2.val with t|t|t
        · exact .inl (mid _ _ _ _ _ _ _ _ e (.inr ⟨f,t⟩))
        · have eq : u.2 = v.2 := by
            rcases u with ⟨_,c,a⟩
            rcases v with ⟨_,z,w⟩
            dsimp at f t ⊢
            subst z;rw [Fin.ext t]
          have eq' : base X G j u = base X G k v := by rw [base,base,e,he,eq]
          have hh := inner_disjoint (mach X j u) (mach X k v) i (len R q v.2.1) b d (distinct _ _ _ _ hn e)
          simp only [yesStart,dur,eq',eq,add_assoc,add_le_add_iff_left]
          exact hh
        · exact .inr (mid _ _ _ _ _ _ _ _ e.symm (.inr ⟨f.symm,t⟩))
      · exact .inr (mid _ _ _ _ _ _ _ _ e.symm (.inl l))
    · exact .inr (early _ _ _ _ _ _ _ _ l)
end JS.Route
