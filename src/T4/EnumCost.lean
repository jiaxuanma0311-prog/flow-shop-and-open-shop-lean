import T4.Enumerate
import T4.SatCost

/-! Enumeration on word records. Each variable scans the actual occurrences once.
Each of the seven range/map lists is traversed at most six more times by append;
the charge of 24 per element covers these passes, building, measuring, and
concatenating the block, with 80 steps of setup per variable. The position
passes include creating both catalogs (ranges, tag injection, pairing with
false/true), writing the constant-size occurrence and clause blocks, and the
final traversals to concatenate them and attach membership witnesses. -/

namespace FinalT4
variable {C V A : Type} [Catalog C] [DecidableEq V] (g : Formula C V)

def runChunks (f : V → Nat → List A) : List V → List A × Nat
  | [] => ([],1)
  | v :: vs =>
    let q := runK g v
    let b := f v q.1
    let t := runChunks f vs
    (b ++ t.1, t.2 + q.2 + 24*b.length+80)

theorem runChunks_eq (f : V → Nat → List A) (l : List V) :
    (runChunks g f l).1 = l.flatMap (fun v => f v (k g v)) := by
  induction l <;> simp_all [runChunks,runK_eq]

theorem runChunks_cost [Fintype C] (f : V → Nat → List A)
    (hf : ∀ v q, (f v q).length ≤ 20*q+2) (l : List V) :
    (runChunks g f l).2 ≤ 2000*(Fintype.card C+1)*l.length + 1 := by
  induction l with
  | nil => simp [runChunks]
  | cons v vs ih =>
    have hk := k_le g v
    have hc := runK_cost g v
    have hb := hf v (k g v)
    rw [List.length_cons,Nat.mul_succ]
    simp only [runChunks,runK_eq]
    omega

variable [Catalog V]

def runRawM : List (Mac C V) × Nat :=
  let s := runChunks g (mChunk (C:=C)) Catalog.ls
  let os := positions (C:=C)
  let r := s.1 ++ os.flatMap mMarks ++ Catalog.ls.map Mac.clause
  (r,s.2+80*os.length+20*r.length+100)

def runRawJ : List (Job C V) × Nat :=
  let s := runChunks g (jChunk (C:=C)) Catalog.ls
  let os := positions (C:=C)
  let r := s.1 ++ os.flatMap jMarks
  (r,s.2+80*os.length+20*r.length+100)

theorem runRawM_eq : (runRawM g).1 = mList g := by
  simp only [runRawM,runChunks_eq,mList]

theorem runRawJ_eq : (runRawJ g).1 = jList g := by
  simp only [runRawJ,runChunks_eq,jList]

def runM : List (M g) × Nat :=
  let s := runRawM g
  let h : ∀ x ∈ s.1, mLive g x := fun x hx =>
    (mList_mem g x).mp (by rw [← runRawM_eq g]; exact hx)
  (s.1.attachWith (mLive g) h,s.2)

def runJ : List (J g) × Nat :=
  let s := runRawJ g
  let h : ∀ x ∈ s.1, jLive g x := fun x hx =>
    (jList_mem g x).mp (by rw [← runRawJ_eq g]; exact hx)
  (s.1.attachWith (jLive g) h,s.2)

theorem runM_eq : (runM g).1 = Catalog.ls := by
  simp only [runM,mCatalog,tagged,runRawM_eq]

theorem runJ_eq : (runJ g).1 = Catalog.ls := by
  simp only [runJ,jCatalog,tagged,runRawJ_eq]

def runOrder : List ((M g ⊕ J g) × Fin 3) × Nat :=
  let ms := runM g
  let js := runJ g
  let vs := ms.1.map Sum.inl ++ js.1.map Sum.inr
  (vs ×ˢ List.finRange 3, ms.2 + js.2 + 32*vs.length+20)

theorem runOrder_eq : (runOrder g).1 = Catalog.ls := by
  simp only [runOrder,runM_eq,runJ_eq]
  rfl

variable [Fintype C] [Fintype V]

theorem runM_cost : (runM g).2 ≤ 10000*(Fintype.card C+1)*(Fintype.card V+1) := by
  have h := runChunks_cost g (mChunk (C:=C))
    (fun v q => by rw [mChunk_length]; omega) Catalog.ls
  rw [catalog_length] at h
  change (runChunks g (mChunk (C:=C)) Catalog.ls).2 +
    80*(positions (C:=C)).length + 20*(runRawM g).1.length+100 ≤ _
  rw [runRawM_eq,mList_length,positions_length]
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
  omega

theorem runJ_cost : (runJ g).2 ≤ 10000*(Fintype.card C+1)*(Fintype.card V+1) := by
  have h := runChunks_cost g (jChunk (C:=C))
    (fun v q => by rw [jChunk_length]) Catalog.ls
  rw [catalog_length] at h
  change (runChunks g (jChunk (C:=C)) Catalog.ls).2 +
    80*(positions (C:=C)).length + 20*(runRawJ g).1.length+100 ≤ _
  rw [runRawJ_eq,jList_length,positions_length]
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
  omega

theorem runOrder_cost [DecidableEq C] :
    (runOrder g).2 ≤ 30000*(Fintype.card C+1)*(Fintype.card V+1) := by
  have hm := runM_cost g
  have hj := runJ_cost g
  simp only [runOrder,List.length_append,List.length_map,runM_eq,runJ_eq,
    catalog_length,m_card,j_card]
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hm hj ⊢
  omega

end FinalT4
