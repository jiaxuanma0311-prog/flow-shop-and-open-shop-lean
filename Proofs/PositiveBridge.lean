import Positive

/- Section 4. From integer operation start times to group records.
   Machine indices start at 0. Jobs may belong to any type α. -/
namespace FlowPositive.Bridge

variable {α : Type} {m W D R : Nat}

structure Schedule (α : Type) (m W D : Nat) where
  start : α → Nat → Nat
  proc : α → Nat → Nat
  pos : ∀ j i, i < m → 1 ≤ proc j i
  next : ∀ j i, i+1 < m → start j i + proc j i ≤ start j (i+1)
  mutex : ∀ i, i < m → ∀ j k, j ≠ k →
    start j i + proc j i ≤ start k i ∨ start k i + proc k i ≤ start j i
  finish : ∀ j i, i < m → start j i + proc j i ≤ W*D

variable (S : Schedule α m W D)

def stop (j : α) (i : Nat) := S.start j i + S.proc j i

theorem before (j : α) {i k : Nat} (hik : i < k) (hk : k < m) :
    stop S j i ≤ S.start j k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := S.next j k hk
    by_cases eq : i = k
    · subst i; exact step
    · have := ih (by omega) (by omega)
      omega

theorem stop_mono (j : α) {i k : Nat} (hik : i ≤ k) (hk : k < m) :
    stop S j i ≤ stop S j k := by
  by_cases eq : i = k
  · subst i; exact Nat.le_refl _
  · exact Nat.le_trans (before S j (by omega : i < k) hk) (Nat.le_add_right _ _)

theorem divide {x y : Nat} (hw : 0 < W) (h : x ≤ y) : x/W ≤ y/W :=
  (Nat.le_div_iff_mul_le hw).2 (Nat.le_trans (Nat.div_mul_le_self _ _) h)

theorem divide_cap {x : Nat} (hw : 0 < W) (h : x ≤ W*D) : x/W ≤ D := by
  have h' := divide hw h
  rwa [Nat.mul_comm W D,Nat.mul_div_cancel _ hw] at h'

structure Slot (α : Type) where
  j : α
  i : Nat

structure Plan (α : Type) where
  q : Nat
  n : Nat
  slots : List (Slot α)

def recOf (last : Nat) (x : Slot α) : Record :=
  ⟨S.start x.j x.i / W, stop S x.j last / W⟩

def level (last : Nat) (a : Plan α) : Level :=
  ⟨a.q, a.n, a.slots.map (recOf S last)⟩

/-- Construction data only. No label inequalities are part of Layout. -/
def Layout (R last : Nat) : List (Plan α) → Prop
  | [] => True
  | a :: ls =>
    a.n*a.q = R ∧
    (∀ x ∈ a.slots, x.i ≤ last ∧ last < m ∧ S.proc x.j x.i = W*a.q+1) ∧
    (∀ b ∈ ls, 4*b.q ≤ a.q ∧
      ∀ x ∈ b.slots, ∀ y ∈ a.slots, x.i < y.i ∧ x.j ≠ y.j) ∧
    Layout R last ls

theorem slot_bounds (hw : 0 < W) {last q : Nat} {x : Slot α}
    (h : x.i ≤ last ∧ last < m ∧ S.proc x.j x.i = W*q+1) :
    (recOf S last x).u + q ≤ (recOf S last x).e ∧ (recOf S last x).e ≤ D := by
  refine ⟨scaled_step hw ?_, divide_cap hw (S.finish x.j last h.2.1)⟩
  rw [← h.2.2]
  exact stop_mono S x.j h.1 h.2.1

theorem visit (hw : 0 < W) {last q Q : Nat} {x y : Slot α}
    (hx : S.proc x.j x.i = W*q+1)
    (hy : y.i ≤ last ∧ last < m ∧ S.proc y.j y.i = W*Q+1)
    (pair : x.i < y.i ∧ x.j ≠ y.j) :
    Visits (recOf S last x) q (recOf S last y) Q := by
  have ym := Nat.lt_of_le_of_lt hy.1 hy.2.1
  refine ⟨S.start x.j y.i / W, scaled_step hw ?_, ?_, divide hw ?_⟩
  · rw [← hx]
    exact before S x.j pair.1 ym
  · rcases S.mutex y.i ym x.j y.j pair.2 with left | right
    · exact Or.inl (divide hw (Nat.le_trans (Nat.le_add_right _ _) left))
    · rw [hy.2.2] at right
      exact Or.inr (scaled_step hw right)
  · exact Nat.le_trans (Nat.le_add_right _ _) (stop_mono S x.j hy.1 hy.2.1)

theorem details {last : Nat} {ls : List (Plan α)} (h : Layout S R last ls) :
    ∀ a ∈ ls, ∀ x ∈ a.slots, x.i ≤ last ∧ last < m ∧ S.proc x.j x.i = W*a.q+1 := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    intro b hb
    rcases List.mem_cons.mp hb with eq | mem
    · subst b; exact h.2.1
    · exact ih h.2.2.2 b mem

theorem record_model (hw : 0 < W) {last : Nat} {ls : List (Plan α)}
    (h : Layout S R last ls) : Good R (ls.map (level S last)) := by
  induction ls with
  | nil => exact True.intro
  | cons a ls ih =>
    refine ⟨h.1,?_,?_,ih h.2.2.2⟩
    · intro r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      exact (slot_bounds S hw (h.2.1 x hx)).1
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      obtain ⟨size,pair⟩ := h.2.2.1 b hb
      refine ⟨size,?_⟩
      intro s hs r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      exact visit S hw (details S h.2.2.2 b hb x hx).2.2 (h.2.1 y hy) (pair x hx y hy)

/- A job visits a sequence of selected groups. [lo,hi) is a segment of
   machine indices. A selected group has a designated machine i and ends
   at last. Its records must occur in the representative's type. -/
structure Hit (α : Type) where
  i : Nat
  last : Nat
  actual : Plan α

def atHit (j : α) (x : Hit α) := recOf S x.last ⟨j,x.i⟩

def InOrder : List (Hit α) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.last < y.i) ∧ InOrder xs

def boundary (j : α) (k : Nat) :=
  if k = 0 then 0 else stop S j (k-1) / W

theorem cut_left (hw : 0 < W) {lo i : Nat} (j : α) (h : lo ≤ i) (hi : i < m) :
    boundary S j lo ≤ S.start j i / W := by
  unfold boundary
  split
  · exact Nat.zero_le _
  · exact divide hw (before S j (by omega) hi)

theorem cut_right (hw : 0 < W) {last hi : Nat} (j : α) (h : last < hi) (hm : hi ≤ m) :
    stop S j last / W ≤ boundary S j hi := by
  rw [boundary,if_neg (by omega)]
  exact divide hw (stop_mono S j (by omega) (by omega))

theorem cut_mono (hw : 0 < W) {lo hi : Nat} (j : α) (h : lo ≤ hi) (hm : hi ≤ m) :
    boundary S j lo ≤ boundary S j hi := by
  by_cases eq : lo = hi
  · subst lo; exact Nat.le_refl _
  · exact Nat.le_trans (cut_left S hw j (Nat.le_refl lo) (by omega))
      (Nat.le_trans (divide hw (Nat.le_add_right _ _)) (cut_right S hw j (by omega) hm))

theorem cut_cap (hw : 0 < W) {hi : Nat} (j : α) (hm : hi ≤ m) :
    boundary S j hi ≤ D := by
  unfold boundary
  split
  · omega
  · exact divide_cap hw (S.finish j (hi-1) (by omega))

theorem ordered_records (hw : 0 < W) (j : α) {xs : List (Hit α)} (hx : InOrder xs)
    (valid : ∀ x ∈ xs, x.i < m) : Ordered (xs.map (atHit S j)) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_,ih hx.2 (fun y hy => valid y (List.mem_cons_of_mem _ hy))⟩
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    exact divide hw (before S j (hx.1 y hy) (valid y (List.mem_cons_of_mem _ hy)))

/-- Each selected group contributes the designated operation of job j.
    Only one direction of inclusion of the record sets is required.
    Identical types give both directions, even when duplicates are removed. -/
def Traverses (j : α) : List Level → Nat → Prop
  | [], lo => lo ≤ m
  | a :: rest, lo =>
    ∃ (hi : Nat) (xs : List (Hit α)), lo ≤ hi ∧ hi ≤ m ∧ xs.length = a.n ∧ InOrder xs ∧
      (∀ x ∈ xs, lo ≤ x.i ∧ x.i ≤ x.last ∧ x.last < hi ∧
        (⟨j,x.i⟩ : Slot α) ∈ x.actual.slots ∧
        ∀ r ∈ (level S x.last x.actual).rs, r ∈ a.rs) ∧ Traverses j rest hi

theorem job_of_traversal (hw : 0 < W) (j : α) {xs : List Level} {lo : Nat}
    (h : Traverses S j xs lo) : Job D xs (boundary S j lo) := by
  induction xs generalizing lo with
  | nil => exact cut_cap S hw j h
  | cons a xs ih =>
    obtain ⟨hi,ys,lh,hm,len,ord,mem,rest⟩ := h
    refine ⟨ys.map (atHit S j),boundary S j hi,by simp [len],?_,?_,
      cut_mono S hw j lh hm,cut_cap S hw j hm,ih rest⟩
    · apply ordered_records S hw j ord
      intro y hy
      obtain ⟨_,h₁,h₂,_⟩ := mem y hy
      omega
    · intro r hr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      obtain ⟨h₁,h₂,h₃,hslot,inc⟩ := mem y hy
      exact ⟨inc _ (List.mem_map.mpr ⟨_,hslot,rfl⟩),
        cut_left S hw (i:=y.i) j h₁ (by omega),cut_right S hw (last:=y.last) j h₃ hm⟩

/-- End of the repeated-group argument. The representatives have a physical
    layout. No job can traverse the designated levels throughout the route. -/
theorem designation_from_schedule {β : Type} {ℓ d : Nat}
    (T : Schedule α m W (ℓ*d)) (hw : 0 < W) (pos : 0 < ℓ)
    (last : Nat → β → Nat) (plans : Nat → β → List (Plan α))
    (layout : ∀ k, k < ℓ → ∀ v, Layout T R (last k v) (plans k v))
    (size : ∀ k, k < ℓ → ∀ v, 3*d < 2*((plans k v).length*R)) :
    ∃ b : Nat → β → Level,
      (∀ k, k < ℓ → ∀ v, b k v ∈ (plans k v).map (level T (last k v))) ∧
      ∀ vs : List β, vs.length = ℓ → ∀ j : α, ¬ Traverses T j (selected b 0 vs) 0 := by
  let sections := fun k v => (plans k v).map (level T (last k v))
  have good : ∀ k, k < ℓ → ∀ v, Good R (sections k v) ∧ 3*d < 2*((sections k v).length*R) := by
    intro k hk v
    exact ⟨record_model T hw (layout k hk v),by simpa [sections] using size k hk v⟩
  obtain ⟨b,hb,block⟩ := global_designation pos sections good
  refine ⟨b,hb,?_⟩
  intro vs len j h
  exact block vs len (job_of_traversal T hw j h)

#print axioms record_model
#print axioms job_of_traversal
#print axioms designation_from_schedule

end FlowPositive.Bridge
