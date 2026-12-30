import T4.Base

namespace FinalT4
variable {A B : Type}
abbrev Tape (A : Type) := List (A × Nat × Nat)

def OK (T : Nat) (l : Tape A) : Prop :=
  (l.map Prod.fst).Nodup ∧
  (∀ e ∈ l, 0 < e.2.1 ∧ e.2.1 ≤ 4 ∧ e.2.2 + e.2.1 ≤ T) ∧
  (3 ≤ (l.map (fun e => e.2.1)).sum ∧ (l.map (fun e => e.2.1)).sum ≤ 6 ∧
   l.length + 2 ≤ (l.map (fun e => e.2.1)).sum) ∧
  l.Pairwise (fun e f => Apart e.2.2 e.2.1 f.2.2 f.2.1)

def get [DecidableEq A] : Tape A → A → Nat × Nat
  | [], _ => (0,0)
  | (b,p) :: l, a => if a=b then p else get l a

theorem get_mem [DecidableEq A] {l : Tape A} {a p t}
    (nd : (l.map Prod.fst).Nodup) (h : (a,p,t) ∈ l) : get l a = (p,t) := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨b,y⟩ := e
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp h with he|he
    · cases he; simp [get]
    · have ne : a ≠ b := by rintro rfl; exact nd.1 (List.mem_map.mpr ⟨_,he,rfl⟩)
      simpa [get,ne,Ne.symm ne] using ih nd.2 he

theorem get_pos [DecidableEq A] (l : Tape A) (a : A) (h : 0 < (get l a).1) :
    (a,get l a) ∈ l := by
  induction l with
  | nil => simp [get] at h
  | cons b l ih =>
    obtain ⟨b,y⟩ := b
    by_cases eq : a=b
    · simp [get,eq]
    · simp only [get,if_neg eq] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

def Exact (l : Tape A) (active : A → Prop) (r : A → Nat × Nat) :=
  (∀ a p t, (a,p,t) ∈ l → active a ∧ r a = (p,t)) ∧
  (∀ a, active a → 0 < (r a).1 → (a,r a) ∈ l)

theorem line_good {l : Tape A} {active : A → Prop} [Fintype (Subtype active)]
    {r : A → Nat × Nat} {T} (h : OK T l) (e : Exact l active r) :
    Good (fun a : Subtype active => (r a.val).1) := by
  classical
  let s := Finset.univ.filter (fun a : Subtype active => 0 < (r a.val).1)
  have aux : (s.image Subtype.val) = (l.map Prod.fst).toFinset := by
    ext a
    simp only [s, Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,e.2 _ b.property hb,rfl⟩
    · rintro ⟨⟨b,p,t⟩,hb,rfl⟩
      obtain ⟨b',u⟩ := e.1 b p t hb
      exact ⟨⟨b,b'⟩,by simpa [u] using (h.2.1 _ hb).1,rfl⟩
  have size : s.card = l.length := by
    rw [← Finset.card_image_of_injective s Subtype.val_injective,aux,
      List.toFinset_card_of_nodup h.1,List.length_map]
  have sum : load (fun a : Subtype active => (r a.val).1) =
      (l.map (fun e => e.2.1)).sum := by
    unfold load
    calc
      _ = ∑ a ∈ s, (r a.val).1 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a ha hn
        simp [s] at hn
        exact hn
      _ = ∑ a ∈ s.image Subtype.val, (r a).1 :=
        (Finset.sum_image (f:=fun a => (r a).1) Subtype.val_injective.injOn).symm
      _ = _ := by
        rw [aux,List.sum_toFinset _ h.1,List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        rintro ⟨a,p,t⟩ ha
        simp [(e.1 a p t ha).2]
  unfold Good
  rw [sum]
  exact ⟨h.2.2.1.1,h.2.2.1.2.1,show s.card + 2 ≤ _ by rw [size]; exact h.2.2.1.2.2⟩

theorem OK.sep {T} {l : Tape A} {a b : A} {p t q u} (h : OK T l)
    (ha : (a,p,t) ∈ l) (hb : (b,q,u) ∈ l) (hne : a ≠ b) : Apart t p u q := by
  have pair := h.2.2.2
  clear h
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨s,r⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp ha with hx|hx <;> rcases List.mem_cons.mp hb with hy|hy
    · subst e; cases hy; contradiction
    · subst e; exact s _ hy
    · subst e; exact Apart.symm (s _ hx)
    · exact ih hx hy r

end FinalT4
