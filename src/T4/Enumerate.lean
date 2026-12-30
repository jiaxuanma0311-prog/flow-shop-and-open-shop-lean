import T4.SatProof
import T4.Nodes

namespace FinalT4
variable {C V A B : Type}

def sumCatalog [Catalog A] [Catalog B] : Catalog (A ⊕ B) where
  ls := Catalog.ls.map Sum.inl ++ Catalog.ls.map Sum.inr
  mem := by rintro (a|b) <;> simp [Catalog.mem]
  nodup := List.nodup_append.mpr
    ⟨Catalog.nodup.map Sum.inl_injective, Catalog.nodup.map Sum.inr_injective,
      by simp [List.disjoint_left]⟩

instance [Catalog A] [Catalog B] : Catalog (A ⊕ B) := sumCatalog

instance [Catalog C] : Catalog (Option C) where
  ls := none :: Catalog.ls.map some
  mem := by rintro (_|c) <;> simp [Catalog.mem]
  nodup := List.nodup_cons.mpr ⟨by simp, Catalog.nodup.map (Option.some_injective _)⟩

instance [Catalog A] (n : Nat) : Catalog (A × Fin n) where
  ls := Catalog.ls ×ˢ List.finRange n
  mem := by rintro ⟨c,b⟩; simp [Catalog.mem]
  nodup := Catalog.nodup.product (List.nodup_finRange _)

/-- All variable nodes, with q equal to the number of occurrences. -/
def mChunk (v : V) (q : Nat) : List (Mac C V) :=
  (List.range (4*q+1)).map (.main v) ++
  (List.range (4*q)).map (.flip v false) ++ (List.range (4*q)).map (.flip v true) ++
  (List.range (2*q)).map (.fan v false) ++ (List.range (2*q)).map (.fan v true) ++
  (List.range (2*q)).map (.tail v false) ++ (List.range (2*q)).map (.tail v true)

def jChunk (v : V) (q : Nat) : List (Job C V) :=
  (List.range (2*q+1)).map (.port v false) ++ (List.range (2*q+1)).map (.port v true) ++
  (List.range (4*q)).map (.tap v false) ++ (List.range (4*q)).map (.tap v true) ++
  (List.range (4*q)).map (.hub v) ++
  (List.range (2*q)).map (.inner v false) ++ (List.range (2*q)).map (.inner v true)

def mMarks (o : Pos C) : List (Mac C V) := [.a0 o,.b0 o,.a2 o,.b2 o,.mid o,.path o]
def jMarks (o : Pos C) : List (Job C V) := [.c0 o,.c2 o,.a1 o,.b1 o,.first o,.last o]

theorem mChunk_length (v : V) (q : Nat) : (mChunk (C:=C) v q).length = 20*q+1 := by
  simp [mChunk]; omega

theorem jChunk_length (v : V) (q : Nat) : (jChunk (C:=C) v q).length = 20*q+2 := by
  simp [jChunk]; omega

theorem mChunk_nodup (v : V) (q : Nat) : (mChunk (C:=C) v q).Nodup := by
  simp only [mChunk, List.nodup_append, and_assoc]
  repeat' apply And.intro
  all_goals first
    | exact List.nodup_range.map (by intro i j h; cases h; rfl)
    | intro x h h'; cases x <;> simp_all

theorem jChunk_nodup (v : V) (q : Nat) : (jChunk (C:=C) v q).Nodup := by
  simp only [jChunk, List.nodup_append, and_assoc]
  repeat' apply And.intro
  all_goals first
    | exact List.nodup_range.map (by intro i j h; cases h; rfl)
    | intro x h h'; cases x <;> simp_all

theorem flat_unique {l : List A} {f : A → List B}
    (hl : l.Nodup) (h1 : ∀ a, (f a).Nodup)
    (h2 : ∀ a b, a ≠ b → (f a).Disjoint (f b)) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun a _ => h1 a,List.Pairwise.imp (fun h => h2 _ _ h) hl⟩

variable [Catalog C] [Catalog V] [DecidableEq V] (g : Formula C V)
def mList : List (Mac C V) :=
  Catalog.ls.flatMap (fun v => mChunk v (k g v)) ++
    positions.flatMap mMarks ++ Catalog.ls.map .clause

def jList : List (Job C V) :=
  Catalog.ls.flatMap (fun v => jChunk v (k g v)) ++ positions.flatMap jMarks

set_option maxHeartbeats 800000 in
theorem mList_nodup : (mList g).Nodup := by
  unfold mList
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨flat_unique Catalog.nodup (fun v => mChunk_nodup v _) ?_,
     flat_unique positions_nodup (by intro o; simp [mMarks]) ?_,?_⟩,
     Catalog.nodup.map (by intro a b h; cases h; rfl), ?_⟩
  · intro v w ne x hx hy
    cases x <;> simp [mChunk] at hx hy <;> simp_all
    all_goals rcases hx with h|h <;> rcases hy with t|t <;> exact ne (h.2.1.trans t.2.1.symm)
  · intro v w ne x hx hy
    cases x <;> simp [mMarks] at hx hy <;> simp_all
  · intro x hx hy
    cases x <;> simp [List.mem_flatMap,mChunk,mMarks] at hx hy
  · intro x hx hy
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
    simp [List.mem_flatMap,mChunk,mMarks] at hx

set_option maxHeartbeats 800000 in
theorem jList_nodup : (jList g).Nodup := by
  unfold jList
  refine List.nodup_append.mpr ⟨flat_unique Catalog.nodup (fun v => jChunk_nodup v _) ?_,
    flat_unique positions_nodup (by intro o; simp [jMarks]) ?_,?_⟩
  · intro v w ne x hx hy
    cases x <;> simp [jChunk] at hx hy <;> simp_all
    all_goals rcases hx with h|h <;> rcases hy with t|t <;> exact ne (h.2.1.trans t.2.1.symm)
  · intro v w ne x hx hy
    cases x <;> simp [jMarks] at hx hy <;> simp_all
  · intro x hx hy
    cases x <;> simp [List.mem_flatMap,jChunk,jMarks] at hx hy

theorem mList_mem (x : Mac C V) : x ∈ mList g ↔ mLive g x := by
  cases x <;> simp [mList,mLive,mChunk,mMarks,List.mem_flatMap,Catalog.mem,positions_mem,Nat.lt_succ_iff]
  all_goals rename_i _ a _; cases a <;> simp

theorem jList_mem (x : Job C V) : x ∈ jList g ↔ jLive g x := by
  cases x <;> simp [jList,jLive,jChunk,jMarks,List.mem_flatMap,Catalog.mem,positions_mem,Nat.lt_succ_iff]
  all_goals rename_i _ a _; cases a <;> simp

def tagged {p : A → Prop} (l : List A) (nd : l.Nodup) (ok : ∀ x, x ∈ l ↔ p x) :
    Catalog (Subtype p) where
  ls := l.attachWith p (fun x h => (ok x).mp h)
  mem := fun x => (List.mem_attachWith _ _).mpr ((ok _).mpr x.property)
  nodup := List.Nodup.of_map Subtype.val (by rw [List.attachWith_map_subtype_val]; exact nd)

instance mCatalog : Catalog (M g) := tagged (mList g) (mList_nodup g) (mList_mem g)
instance jCatalog : Catalog (J g) := tagged (jList g) (jList_nodup g) (jList_mem g)

instance [DecidableEq C] : Fintype (M g) := Fintype.ofList Catalog.ls Catalog.mem
instance [DecidableEq C] : Fintype (J g) := Fintype.ofList Catalog.ls Catalog.mem

private theorem affine_sum (l : List A) (u : A → Nat) (a b : Nat) :
    (l.map (fun x => a*u x+b)).sum = a*(l.map u).sum + b*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add,Nat.mul_one]
    omega

private theorem marks_length (l : List A) (f : A → List B) (h : ∀ a, (f a).length = 6) :
    (l.flatMap f).length = 6*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,h,ih]
    omega

variable [Fintype C] [Fintype V]

theorem kList_sum : (Catalog.ls.map (k g)).sum = 3 * Fintype.card C := by
  rw [← List.sum_toFinset _ Catalog.nodup]
  rw [show (Catalog.ls (A:=V)).toFinset = Finset.univ by ext; simp [Catalog.mem]]
  exact sum_k g

theorem mList_length : (mList g).length = Fintype.card V + 79 * Fintype.card C := by
  rw [mList,List.length_append,List.length_append,
    marks_length positions mMarks (fun _ => rfl), List.length_map, List.length_flatMap]
  simp only [Function.comp_def,mChunk_length,positions_length,catalog_length]
  rw [affine_sum,kList_sum,catalog_length]
  omega

theorem jList_length : (jList g).length = 2 * Fintype.card V + 78 * Fintype.card C := by
  rw [jList,List.length_append,
    marks_length positions jMarks (fun _ => rfl), List.length_flatMap]
  simp only [Function.comp_def,jChunk_length,positions_length]
  rw [affine_sum,kList_sum,catalog_length]
  omega

theorem m_card [DecidableEq C] : Fintype.card (M g) = Fintype.card V + 79 * Fintype.card C := by
  rw [← catalog_length]
  simp only [mCatalog,tagged,List.length_attachWith,mList_length]

theorem j_card [DecidableEq C] : Fintype.card (J g) = 2 * Fintype.card V + 78 * Fintype.card C := by
  rw [← catalog_length]
  simp only [jCatalog,tagged,List.length_attachWith,jList_length]

end FinalT4
