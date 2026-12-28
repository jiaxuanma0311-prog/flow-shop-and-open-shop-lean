import OpenGlobal

namespace FlowShop.OpenShop.Global.Padding

abbrev Vertex := Bool × Nat
def Touch (v : Vertex) (e : Edge) : Prop :=
  (v.1 = false ∧ v.2 = e.1) ∨ (v.1 = true ∧ v.2 = e.2)

structure Base (P : Matrix) (T : Nat) (s : Edge → Nat) : Prop where
  fin : ∀ e, 0 < P e → s e + P e ≤ T
  sep : ∀ e f, Meet e f → 0 < P e → 0 < P f → Apart (s e) (P e) (s f) (P f)

/- Every node is (original vertex, side-swap flag, copy index). -/
inductive Op where
  | old (b : Bool) (i : Fin 3) (e : Edge)
  | add (v : Vertex) (i : Fin 3) (t : Nat)

def Inc (v : Vertex) (b : Bool) (i : Fin 3) : Op → Prop
  | .old c j e => b = c ∧ i = j ∧ Touch v e
  | .add w j t => v = w ∧ ((b = false ∧ i = j) ∨ (b = true ∧ i.val = (j.val + t)%3))

def cost (P : Matrix) (L : Vertex → Nat) : Op → Nat
  | .old _ _ e => P e
  | .add v _ t => if t < 6 - L v then 1 else 0

structure Padded (P : Matrix) (L : Vertex → Nat) (T : Nat) (S : Op → Nat) : Prop where
  fin : ∀ a, 0 < cost P L a → S a + cost P L a ≤ T
  sep : ∀ v b i a c, Inc v b i a → Inc v b i c → a ≠ c →
    0 < cost P L a → 0 < cost P L c → Apart (S a) (cost P L a) (S c) (cost P L c)

theorem restrict_schedule {P L T S} (h : Padded P L T S) :
    Base P T (fun e => S (.old false 0 e)) := by
  refine ⟨fun e => h.fin (.old false 0 e),?_⟩
  intro e f m he hf
  obtain ⟨v,ve,vf⟩ : ∃ v, Touch v e ∧ Touch v f := by
    rcases m.2 with a | a
    · exact ⟨(false,e.1),Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,a⟩⟩
    · exact ⟨(true,e.2),Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,a⟩⟩
  exact h.sep v false 0 (.old false 0 e) (.old false 0 f)
    ⟨rfl,rfl,ve⟩ ⟨rfl,rfl,vf⟩ (by intro eq; cases eq; exact m.1 rfl) he hf

/- Delete occupied slots from a list, losing at most one slot per deletion. -/
theorem remaining (busy all : List Nat) (nd : all.Nodup) :
    ∃ xs : List Nat, xs.Nodup ∧ all.length ≤ xs.length + busy.length ∧
      ∀ t, t ∈ xs → t ∈ all ∧ t ∉ busy := by
  induction busy generalizing all with
  | nil => exact ⟨all,nd,by simp,fun _ h => ⟨h,by simp⟩⟩
  | cons a rest ih =>
    obtain ⟨xs,d,n,sub⟩ := ih (all.erase a) (nd.erase a)
    refine ⟨xs,d,?_,?_⟩
    · rw [List.length_cons]
      by_cases h : a ∈ all
      · rw [List.length_erase_of_mem h] at n
        omega
      · rw [List.erase_of_not_mem h] at n
        omega
    · intro t ht
      obtain ⟨u,w⟩ := sub t ht
      refine ⟨List.mem_of_mem_erase u,?_⟩
      intro m
      rcases List.mem_cons.mp m with rfl | hr
      · exact nd.not_mem_erase u
      · exact w hr

theorem positions {xs : List Nat} (nd : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (eq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at eq
      exact (no (eq.symm ▸ List.getElem_mem _)).elim
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at eq
      exact (no (eq ▸ List.getElem_mem _)).elim
    · simp only [List.getElem_cons_succ] at eq
      exact congrArg Nat.succ (ih d _ _ eq)

def Free (P : Matrix) (s : Edge → Nat) (v : Vertex) (T deficit : Nat) (f : Nat → Nat) :=
  (∀ i, i < deficit → f i < T) ∧
  (∀ i j, i < deficit → j < deficit → f i = f j → i = j) ∧
  ∀ i e, i < deficit → Touch v e → 0 < P e → Apart (f i) 1 (s e) (P e)

theorem free_slots {P : Matrix} {v : Vertex} {T : Nat} (hT : 6 ≤ T) (s : Edge → Nat)
    (es : List Edge) (covers : ∀ e, Touch v e → 0 < P e → e ∈ es) :
    ∃ f, Free P s v T (6 - (es.map P).sum) f := by
  let busy := es.flatMap (fun e => (List.range (P e)).map (fun k => s e + k))
  have count : busy.length = (es.map P).sum := by
    simp [busy,List.length_flatMap]
  obtain ⟨xs,nd,n,sub⟩ := remaining busy (List.range T) List.nodup_range
  rw [List.length_range,count] at n
  let f := fun i => if h : i < xs.length then xs[i] else 0
  have mem : ∀ i, i < 6 - (es.map P).sum → f i ∈ xs := by
    intro i hi
    simp only [f,dif_pos (show i < xs.length by omega)]
    exact List.getElem_mem _
  refine ⟨f,fun i hi => List.mem_range.mp (sub _ (mem i hi)).1,?_,?_⟩
  · intro i j hi hj eq
    have a : i < xs.length := by omega
    have b : j < xs.length := by omega
    simp only [f,dif_pos a,dif_pos b] at eq
    exact positions nd a b eq
  · intro i e hi ve pe
    by_cases a : Apart (f i) 1 (s e) (P e)
    · exact a
    apply False.elim
    apply (sub _ (mem i hi)).2
    unfold Apart at a
    exact List.mem_flatMap.mpr ⟨e,covers e ve pe,List.mem_map.mpr
      ⟨f i - s e,List.mem_range.mpr (by omega),by omega⟩⟩

def liftTime (s : Edge → Nat) (f : Vertex → Nat → Nat) : Op → Nat
  | .old _ _ e => s e
  | .add v _ t => f v t

theorem active (c : Prop) [Decidable c] :
    0 < (if c then 1 else 0 : Nat) ↔ c := by
  by_cases h : c <;> simp [h]

theorem extend_schedule {P L T s} (base : Base P T s) {f : Vertex → Nat → Nat}
    (free : ∀ v, Free P s v T (6 - L v) (f v)) :
    Padded P L T (liftTime s f) := by
  constructor
  · intro a ha
    cases a with
    | old b i e => exact base.fin e ha
    | add v j t =>
      simp [cost,active] at ha
      simp only [liftTime,cost,if_pos ha]
      exact (free v).1 t ha
  · intro v b i a c u w ne ha hc
    cases a <;> cases c
    · rename_i x j e y k g
      obtain ⟨rfl,rfl,ve⟩ := u
      obtain ⟨rfl,rfl,vg⟩ := w
      have m : Meet e g := by
        refine ⟨by intro eq; subst g; exact ne rfl,?_⟩
        rcases ve with ⟨h,r⟩ | ⟨h,r⟩ <;> rcases vg with ⟨k,t⟩ | ⟨k,t⟩
        · exact Or.inl (r.symm.trans t)
        · simp_all
        · simp_all
        · exact Or.inr (r.symm.trans t)
      exact base.sep e g m ha hc
    · rename_i x j e y k t
      obtain ⟨_,_,ve⟩ := u
      obtain ⟨rfl,_⟩ := w
      simp [cost,active] at hc
      simp only [liftTime,cost,if_pos hc]
      exact Or.symm ((free _).2.2 t e hc ve ha)
    · rename_i x j t y k e
      obtain ⟨_,_,ve⟩ := w
      obtain ⟨rfl,_⟩ := u
      simp [cost,active] at ha
      simp only [liftTime,cost,if_pos ha]
      exact (free _).2.2 t e ha ve hc
    · rename_i x j t y k r
      obtain ⟨rfl,q⟩ := u
      obtain ⟨rfl,z⟩ := w
      simp [cost,active] at ha hc
      simp only [liftTime,cost,if_pos ha,if_pos hc]
      have meet : j.val = k.val ∨ (j.val+t)%3 = (k.val+r)%3 := by
        rcases q with ⟨h,u⟩ | ⟨h,u⟩ <;> rcases z with ⟨l,w⟩ | ⟨l,w⟩
        · exact Or.inl (congrArg Fin.val (u.symm.trans w))
        · simp_all
        · simp_all
        · exact Or.inr (u.symm.trans w)
      have diff : j.val ≠ k.val ∨ t ≠ r := by
        by_cases a : j.val = k.val
        · have eq := Fin.ext a
          subst k
          exact Or.inr (by intro e; subst r; exact ne rfl)
        · exact Or.inl a
      exact (copy_edge_collision (free _).1 (free _).2.1 j.isLt k.isLt ha hc meet diff).2.2

theorem feasible_iff {P : Matrix} {T : Nat} (hT : 6 ≤ T) (es : Vertex → List Edge)
    (covers : ∀ v e, Touch v e → 0 < P e → e ∈ es v) :
    (∃ S, Padded P (fun v => ((es v).map P).sum) T S) ↔ ∃ s, Base P T s := by
  constructor
  · rintro ⟨S,h⟩
    exact ⟨_,restrict_schedule h⟩
  · rintro ⟨s,h⟩
    let g := fun v => free_slots hT s (es v) (covers v)
    exact ⟨_,extend_schedule h (f := fun v => (g v).choose) (fun v => (g v).choose_spec)⟩

end FlowShop.OpenShop.Global.Padding
