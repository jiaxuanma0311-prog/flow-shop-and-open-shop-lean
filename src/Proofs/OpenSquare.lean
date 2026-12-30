import OpenFinite

/-! Flatten the padded incidence graph to a square matrix. The same
finite index set is used on the two sides. Outside entries are zero. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction
open Padding

def shift (u : Fin 3) (t : Nat) : Fin 3 := ⟨(u.val + t)%3, Nat.mod_lt _ (by decide)⟩

def coord (axis : Bool) : Op → Index
  | .old b j e => if b == axis then ((false,e.1),j) else ((true,e.2),j)
  | .add v j t => (v,if v.1 == axis then j else shift j t)

def direction (axis : Bool) (z : Vertex) : Bool := z.1 != axis

theorem coord_iff (axis : Bool) (x : Index) (a : Op) :
    coord axis a = x ↔ Inc x.1 (direction axis x.1) x.2 a := by
  obtain ⟨⟨z,t⟩,u⟩ := x
  cases a with
  | old b j e =>
    cases z <;> cases b <;> cases axis <;>
      simp [Inc,Touch,direction,coord,eq_comm,and_comm]
  | add v j t =>
    obtain ⟨b,l⟩ := v
    cases z <;> cases b <;> cases axis <;>
      simp [Inc,direction,coord,shift,Fin.ext_iff,eq_comm]

def delta (i j : Fin 3) : Nat := (j.val + 3 - i.val)%3

def decodeCell (x y : Index) : Op :=
  if x.1 = y.1 then
    if x.1.1 then .add x.1 y.2 (delta y.2 x.2) else .add x.1 x.2 (delta x.2 y.2)
  else if x.1.1 then .old true x.2 (y.1.2,x.1.2) else .old false x.2 (x.1.2,y.1.2)

def table (P : Matrix) (L : Vertex → Nat) (x y : Index) :=
  let a := decodeCell x y
  if coord false a = x ∧ coord true a = y then cost P L a else 0

variable {P : Matrix} {L : Vertex → Nat}

theorem decode_coord (low : ∀ v, 3 ≤ L v) (a : Op) (h : 0 < cost P L a) :
    decodeCell (coord false a) (coord true a) = a := by
  cases a with
  | old b j e => cases b <;> simp [coord,decodeCell]
  | add v j t =>
    have hv := low v
    have ht : t < 6 - L v := by
      by_cases u : t < 6 - L v
      · exact u
      · simp [cost,u] at h
    obtain ⟨b,l⟩ := v
    cases b <;> simp [coord,decodeCell,delta,shift] <;> omega

theorem table_coord (low : ∀ v, 3 ≤ L v) (a : Op) (h : 0 < cost P L a) :
    table P L (coord false a) (coord true a) = cost P L a := by
  simp [table,decode_coord low a h]

theorem table_pos {x y} (h : 0 < table P L x y) :
    coord false (decodeCell x y) = x ∧ coord true (decodeCell x y) = y ∧
    table P L x y = cost P L (decodeCell x y) := by
  simp only [table] at *
  split at h
  · rename_i u
    exact ⟨u.1,u.2,if_pos u⟩
  · contradiction

structure Scheduled (A : Index → Index → Nat) (T : Nat) (s : Index → Index → Nat) : Prop where
  finish : ∀ x y, 0 < A x y → s x y + A x y ≤ T
  separate : ∀ x y u v, 0 < A x y → 0 < A u v → (x = u ∨ y = v) →
    (x ≠ u ∨ y ≠ v) → Apart (s x y) (A x y) (s u v) (A u v)

theorem table_schedule {T : Nat} :
    (∃ S, Padded P L T S) → ∃ s, Scheduled (table P L) T s := by
  rintro ⟨S,h⟩
  refine ⟨fun x y => S (decodeCell x y),?_,?_⟩
  · intro x y p
    have eq := (table_pos p).2.2
    rw [eq] at p ⊢
    exact h.fin _ p
  · intro x y u v p q same diff
    obtain ⟨r,c,a⟩ := table_pos p
    obtain ⟨r',c',b⟩ := table_pos q
    rw [a] at p ⊢
    rw [b] at q ⊢
    have ne : decodeCell x y ≠ decodeCell u v := by
      intro eq
      rw [eq] at r c
      exact diff.elim (fun t => t (r.symm.trans r')) (fun t => t (c.symm.trans c'))
    rcases same with rfl | rfl
    · exact h.sep _ _ _ _ _ ((coord_iff false _ _).mp r) ((coord_iff false _ _).mp r') ne p q
    · exact h.sep _ _ _ _ _ ((coord_iff true _ _).mp c) ((coord_iff true _ _).mp c') ne p q

theorem shared_axis {a b : Op} {v d t} (x : Inc v d t a) (y : Inc v d t b) :
    coord false a = coord false b ∨ coord true a = coord true b := by
  let axis : Bool := v.1 != d
  have hd : direction axis v = d := by
    unfold direction axis
    cases v.1 <;> cases d <;> rfl
  have both : coord axis a = coord axis b := by
    have ax := (coord_iff axis (v,t) a).mpr (by simpa only [hd] using x)
    have bx := (coord_iff axis (v,t) b).mpr (by simpa only [hd] using y)
    exact ax.trans bx.symm
  cases e : axis
  · exact Or.inl (e ▸ both)
  · exact Or.inr (e ▸ both)

theorem schedule_table (low : ∀ v, 3 ≤ L v) {T : Nat} :
    (∃ s, Scheduled (table P L) T s) ↔ ∃ S, Padded P L T S := by
  refine ⟨?_,table_schedule⟩
  rintro ⟨s,h⟩
  refine ⟨fun a => s (coord false a) (coord true a),?_,?_⟩
  · intro a p
    have eq := table_coord low a p
    rw [← eq] at p ⊢
    exact h.finish _ _ p
  · intro v d t a b x y ne p q
    have diff : coord false a ≠ coord false b ∨ coord true a ≠ coord true b := by
      by_cases f : coord false a = coord false b
      · right
        intro e
        have j := decode_coord low a p
        rw [f,e,decode_coord low b q] at j
        exact ne j.symm
      · exact Or.inl f
    have eq := table_coord low a p
    have eq' := table_coord low b q
    rw [← eq] at p ⊢
    rw [← eq'] at q ⊢
    exact h.separate _ _ _ _ p q (shared_axis x y) diff

end FlowShop.OpenShop.Global.Assembly.Construction
