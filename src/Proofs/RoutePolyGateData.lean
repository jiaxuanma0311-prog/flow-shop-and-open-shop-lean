import RoutePolyMarks
namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}
namespace Gate
open FlowShop.Game.Projection.Bundle.Apply.Work
open Rows
open MatrixWork (Gates)
variable {I J : Type} {t : ℕ}

def ident [DecidableEq I] (x : Index I) (i : I) := W.nat (x.rank i).val
def ids [DecidableEq I] (x : Index I) := codeList (ident x) x.items
def seed (y : Index J) (u : FlowShop.Game.Seed (ZMod (t+1)) J) :=
  W.pair (field u.1) (Project.mark y u.2)

def tab (x : Index I) (g : I → W) := codeList g x.items
def table (x : Index I) (C : Gates I) :=
  W.pair (tab x fun i => .bit (C.bit i))
    (.pair (tab x fun i => tab x fun j => tab x fun k => .bit (C.band i j k))
      (.pair (tab x fun i => tab x fun j => .bit (C.bnot i j))
        (.pair (tab x fun i => tab x fun j => .bit (C.copy i j))
          (.pair (tab x fun i => .bit (C.one i)) (tab x fun i => .bit (C.zero i))))))

def data [DecidableEq I] (t : ℕ) (o : I) (x : Index I) (y : Index J)
    (C : Gates I) (idx : J → I) (u : FlowShop.Game.Seed (ZMod (t+1)) J) : W :=
  .pair (Project.unary t) (.pair (ident x o) (.pair (table x C)
    (.pair (codeList (fun j => ident x (idx j)) y.items) (seed y u))))

section
variable [DecidableEq I] (x : Index I)
theorem ident_inj : Function.Injective (ident x) :=
  fun _ _ e => x.rank.injective (Fin.ext (W.nat.inj e))

theorem ids_eq : ids x = Project.unary x.items.length :=
  Project.axis_eq x

theorem ord_eq (g : I → W) : ord (codeList g x.items) = ids x := by
  rw [ids_eq]
  simp only [ord,codeList_read,List.length_map,Project.unary]

theorem value (g : I → W) (i : I) : pick (codeList g x.items) (ident x i) = g i := by
  simp only [pick,ident,W.num,codeList_read,List.getElem?_map,Index.rank,Equiv.coe_fn_mk,
    List.getElem?_idxOf (x.covers i),Option.map_some,Option.getD_some]
  rfl
end

def cat (a b : W) := seq (a.list ++ b.list)
def orderedPair (a b : W) :=
  if a.num ≤ b.num then W.pair a b else W.pair b a
def rules (xs o : W) := keepW xs (fun u => decide (u.fst.num ≤ u.snd.num) && !(decide (u = W.pair o o)))
def square (xs : W) := flatW xs (fun a => mapW xs (fun b => .pair a b))
def spine (xs o : W) := W.pair (.pair o o) (cat (rules (square xs) o) xs)

section
variable {a b xs o : W → W}

theorem cat_poly (ha : m.poly a) (hb : m.poly b) : m.poly (fun s => cat (a s) (b s)) :=
  m.cat ha hb

theorem orderedPair_poly (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => orderedPair (a s) (b s)) := by
  have v := m.branch (m.le ha hb) (m.pair ha hb) (m.pair hb ha)
  simp only [W.ok,decide_eq_true_eq] at v
  exact v

theorem rules_poly (hx : m.poly xs) (ho : m.poly o) :
    m.poly (fun s => rules (xs s) (o s)) := by
  have r := m.right m.identity
  have p := m.compose (m.left m.identity) ho
  exact keep_poly (v:=fun s u => decide (u.fst.num ≤ u.snd.num) && !(decide (u = W.pair (o s) (o s))))
    hx (m.both (m.le (m.left r) (m.right r)) (m.neg (m.eq r (m.pair p p))))

theorem square_poly (hx : m.poly xs) : m.poly (fun s => square (xs s)) :=
  flat_poly (v:=fun s a => mapW (xs s) (fun b => .pair a b)) hx
    (map_poly (v:=fun w b => .pair w.snd b) (m.compose (m.left m.identity) hx)
      (m.pair (m.right (m.left m.identity)) (m.right m.identity)))

theorem spine_poly (hx : m.poly xs) (ho : m.poly o) :
    m.poly (fun s => spine (xs s) (o s)) :=
  m.pair (m.pair ho ho) (cat_poly (rules_poly (square_poly hx) ho) hx)
end

section
open FlowShop.Game
variable [LinearOrder I] (x : Index I) (o : I)
def Ordered := ∀ i j : I, i ≤ j ↔ (x.rank i).val ≤ (x.rank j).val
def label : Option (Slot o) → W
  | none => .pair (ident x o) (ident x o)
  | some (.inl a) => .pair (ident x a.val.1) (ident x a.val.2)
  | some (.inr a) => ident x a

theorem pair_label (h : Ordered x) (i j : I) :
    label x o (MatrixWork.pair o i j) = orderedPair (ident x i) (ident x j) := by
  rw [MatrixWork.pair]
  have z : orderedPair (ident x i) (ident x j) = W.pair (ident x (min i j)) (ident x (max i j)) := by
    change (if (x.rank i).val ≤ (x.rank j).val then _ else _) = _
    simp only [← h i j]
    split
    · rename_i e; rw [min_eq_left e,max_eq_right e]
    · rename_i e; rw [min_eq_right (le_of_not_ge e),max_eq_left (le_of_not_ge e)]
  rw [z]
  split
  · rename_i e
    rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
    rfl
  · rfl

theorem label_inj : Function.Injective (label x o) := by
  have e := ident_inj x
  rintro (_|a|a) (_|b|b) h <;> first | rfl | skip
  · obtain ⟨i,j⟩ := W.pair.inj h
    exact False.elim (b.property.2 (Prod.ext (e i).symm (e j).symm))
  · simp [label,ident] at h
  · obtain ⟨i,j⟩ := W.pair.inj h
    exact False.elim (a.property.2 (Prod.ext (e i) (e j)))
  · obtain ⟨i,j⟩ := W.pair.inj h
    exact congrArg some (congrArg Sum.inl (Subtype.ext (Prod.ext (e i) (e j))))
  · simp [label,ident] at h
  · simp [label,ident] at h
  · simp [label,ident] at h
  · exact congrArg some (congrArg Sum.inr (e h))

theorem square_eq :
    square (ids x) =
      codeList (fun a : I × I => W.pair (ident x a.1) (ident x a.2)) (x.prod x).items := by
  simp only [square,ids,flatW,mapW,codeList_read,List.flatMap_map,Function.comp_def]
  unfold codeList
  simp only [List.map_map,Function.comp_def,Index.prod]
  apply congrArg seq
  generalize x.items = l
  have aux : ∀ k : List I, k.flatMap (fun i => l.map (fun j => W.pair (ident x i) (ident x j))) =
      (k ×ˢ l).map (fun z => W.pair (ident x z.1) (ident x z.2)) := by
    intro k
    induction k with
    | nil => rfl
    | cons i k ih =>
      rw [show ((i::k) ×ˢ l) = l.map (fun j => (i,j)) ++ (k ×ˢ l) from rfl,
        List.map_append,List.map_map,List.flatMap_cons,ih]
      rfl
  exact aux l

theorem spine_eq (h : Ordered x) :
    spine (ids x) (ident x o) =
      codeList (label x o) (MatrixWork.optional (MatrixWork.slots x o)).items := by
  let xs := (x.prod x).items
  let P := fun a : I × I => a.1 ≤ a.2 ∧ a ≠ (o,o)
  let enc := fun a : I × I => W.pair (ident x a.1) (ident x a.2)
  have test : (rules (square (ids x)) (ident x o)).list =
      (xs.filter (fun a => decide (P a))).map enc := by
    rw [rules,square_eq,keepW,list_seq,codeList_read,List.filter_map]
    apply congrArg (List.map enc)
    apply List.filter_congr
    rintro ⟨i,j⟩ _
    apply Bool.eq_iff_iff.mpr
    change (decide ((x.rank i).val ≤ (x.rank j).val) &&
      !(decide (W.pair (ident x i) (ident x j) = W.pair (ident x o) (ident x o)))) = true ↔ _
    simp only [Bool.and_eq_true,decide_eq_true_eq,← h i j,Bool.not_eq_true,decide_eq_false_iff_not,
      W.pair.injEq,(ident_inj x).eq_iff,P,Prod.mk.injEq]
    simp [ne_eq]
    tauto
  rw [spine,cat,test,ids,codeList_read]
  simp only [MatrixWork.optional,MatrixWork.slots,MatrixWork.either,Index.select,
    codeList,List.map_cons,List.map_append,List.map_map,Function.comp_def,seq]
  congr 2
  have good : ∀ a ∈ xs.filter (fun a => decide (P a)), P a :=
    fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  exact congrArg (fun l => l ++ x.items.map (ident x))
    (List.attachWith_map_val (f:=enc) good).symm
end
end Gate
namespace Gate
open FlowShop.Game.Projection.Bundle.Apply.Work
open Rows
open MatrixWork (Gates)
variable {I J : Type} {t : ℕ}


def single (xs rel : W) (f : W → W) := mapW (keepW xs fun i => (pick rel i).ok) f
def two (xs rel : W) (f : W → W → W) := flatW xs (fun i => single xs (pick rel i) (f i))
def three (xs rel : W) (f : W → W → W → W) :=
  flatW xs (fun i => two xs (pick rel i) (f i))

section
variable {xs rel : W → W}
theorem single_poly {f : W → W → W} (hx : m.poly xs) (h : m.poly rel)
    (hf : m.poly fun s => f s.fst s.snd) :
    m.poly (fun s => single (xs s) (rel s) (f s)) := by
  have v := m.keep hx (pick_poly (m.compose (m.left m.identity) h) (m.right m.identity))
  exact map_poly (u:=fun s => keepW (xs s) fun i => (pick (rel s) i).ok) (v:=f) v hf

theorem two_poly {f : W → W → W → W} (hx : m.poly xs) (h : m.poly rel)
    (hf : m.poly fun s => f s.fst.fst s.fst.snd s.snd) :
    m.poly (fun s => two (xs s) (rel s) (f s)) :=
  flat_poly (v:=fun s i => single (xs s) (pick (rel s) i) (f s i)) hx
    (single_poly (f:=fun s => f s.fst s.snd) (m.compose (m.left m.identity) hx)
      (pick_poly (m.compose (m.left m.identity) h) (m.right m.identity)) hf)

theorem three_poly {f : W → W → W → W → W} (hx : m.poly xs) (h : m.poly rel)
    (hf : m.poly fun s => f s.fst.fst.fst s.fst.fst.snd s.fst.snd s.snd) :
    m.poly (fun s => three (xs s) (rel s) (f s)) :=
  flat_poly (v:=fun s i => two (xs s) (pick (rel s) i) (f s i)) hx
    (two_poly (f:=fun s => f s.fst s.snd) (m.compose (m.left m.identity) hx)
      (pick_poly (m.compose (m.left m.identity) h) (m.right m.identity)) hf)
end

section
variable {B : Type} [DecidableEq I] (x : Index I) {g : B → W}
theorem flat_id {v : W → W} {u : I → List B}
    (h : ∀ i, v (ident x i) = codeList g (u i)) :
    flatW (ids x) v = codeList g (x.items.flatMap u) := by
  rw [flatW,ids,codeList_read,List.flatMap_map]
  unfold codeList
  rw [List.map_flatMap]
  apply congrArg seq
  apply List.flatMap_congr
  intro i _
  change (v (ident x i)).list = _
  rw [h,codeList_read]

theorem single_eq {v : W → W} {u : I → B} (C : I → Bool)
    (h : ∀ i, v (ident x i) = g (u i)) :
    single (ids x) (tab x fun i => .bit (C i)) v =
      codeList g ((x.items.filter C).map u) := by
  have e : keepW (ids x) (fun i => (pick (tab x fun j => .bit (C j)) i).ok) =
      codeList (ident x) (x.items.filter C) := by
    rw [keepW,ids,codeList_read,List.filter_map]
    apply congrArg seq
    apply congrArg (List.map (ident x))
    apply List.filter_congr
    intro i _
    rw [Function.comp_apply,tab,value]
    rfl
  rw [single,e]
  exact map_list (fun i _ => h i)

theorem two_eq {v : W → W → W} {u : I → I → B} (C : I → I → Bool)
    (h : ∀ i j, v (ident x i) (ident x j) = g (u i j)) :
    two (ids x) (tab x fun i => tab x fun j => .bit (C i j)) v =
      codeList g (x.items.flatMap fun i => (x.items.filter (C i)).map (u i)) := by
  rw [two]
  apply flat_id
  intro i
  rw [tab,value]
  exact single_eq x _ (h i)

theorem three_eq {v : W → W → W → W} {u : I → I → I → B} (C : I → I → I → Bool)
    (h : ∀ i j k, v (ident x i) (ident x j) (ident x k) = g (u i j k)) :
    three (ids x) (tab x fun i => tab x fun j => tab x fun k => .bit (C i j k)) v =
      codeList g (x.items.flatMap fun i => x.items.flatMap fun j =>
        (x.items.filter (C i j)).map (u i j)) := by
  rw [three]
  apply flat_id
  intro i
  rw [tab,value]
  exact two_eq x _ (h i)

theorem cat_eq (f : B → W) (a b : List B) :
    cat (codeList f a) (codeList f b) = codeList f (a++b) := by
  simp only [cat,codeList_read,codeList,list_seq,List.map_append]
end
end Gate
end SharpFlow.RoutePoly
