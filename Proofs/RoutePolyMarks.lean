import RoutePolyProject
namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}

namespace Project
open FlowShop.OpenShop.Global.Assembly.Construction (distinctList)
open FlowShop.Game.Projection.Bundle.Apply.Work

def base0 (j : W) := j.fst.snd.fst
def keys (jobs : W) := seq (distinctList (jobs.list.map fun j => (base0 j).snd))

/-- Recover the ordered list of mark vectors from first-layer seeds.
The trailing repetitions are removed by retaining last occurrences. -/
def rebuild (s : W) : W :=
  let jobs := s.snd.snd
  let marks := keys jobs
  let p := ord jobs.fst.snd
  let addr := ord (base0 jobs.fst)
  .pair (.pair p (.pair addr marks))
    (.pair (.nat (s.fst.num+marks.list.length)) s.snd)

theorem rebuild_poly (m : Native D) : m.poly rebuild := by
  have jobs := m.right (m.right m.identity)
  have first := m.left jobs
  have g := m.map jobs (m.right (m.left (m.right (m.left (m.right m.identity)))))
  have w := m.dedup g
  simp only [list_seq] at w
  exact m.pair (m.pair (ord_poly (m.right first))
    (m.pair (ord_poly (m.left (m.right (m.left first)))) w))
      (m.pair (m.add (m.left m.identity) (m.len w)) (m.right m.identity))

theorem drop_duplicates (u v : List W) (all : ∀ x ∈ u, x ∈ v) :
    distinctList (u++v) = distinctList v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,distinctList,if_pos (List.mem_append_right u (all a List.mem_cons_self))]
    exact ih (fun x h => all x (List.mem_cons_of_mem _ h))

theorem keep_nodup (u : List W) (nd : u.Nodup) : distinctList u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    rw [distinctList,if_neg h,ih n]

theorem repeated {A : Type} (v : W) (xs : List A) (ys : List W) (hx : xs ≠ []) :
    distinctList ((xs.map (fun _ => v)) ++ ys) = distinctList (v::ys) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons z zs =>
      rw [List.map_cons,List.cons_append,distinctList,if_pos (by simp)]
      exact ih (by simp)

theorem product_left {A B : Type} (xs : List A) (ys : List B) (f : A → W)
    (hy : ys ≠ []) :
    distinctList ((xs ×ˢ ys).map (fun z => f z.1)) = distinctList (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show ((x::xs) ×ˢ ys) = ys.map (fun y => (x,y)) ++ (xs ×ˢ ys) from rfl,List.map_append,List.map_map,List.map_cons]
    simp only [Function.comp_def]
    rw [repeated _ _ _ hy]
    have eq : f x ∈ (xs ×ˢ ys).map (fun z => f z.1) ↔ f x ∈ xs.map f := by
      constructor
      · intro h
        obtain ⟨v,m,e⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨v.1,(List.mem_product.mp m).1,e⟩
      · intro h
        obtain ⟨v,m,e⟩ := List.mem_map.mp h
        obtain ⟨y,w⟩ := List.exists_mem_of_ne_nil ys hy
        exact List.mem_map.mpr ⟨(v,y),List.mem_product.mpr ⟨m,w⟩,e⟩
    simp only [distinctList,eq,ih]

theorem product_right {A B : Type} (xs : List A) (ys : List B) (f : B → W)
    (hx : xs ≠ []) :
    distinctList ((xs ×ˢ ys).map (fun z => f z.2)) = distinctList (ys.map f) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [show ((x::xs) ×ˢ ys) = ys.map (fun y => (x,y)) ++ (xs ×ˢ ys) from rfl,List.map_append,List.map_map]
    cases xs with
    | nil => simp [Function.comp_def]
    | cons a as' =>
      apply Eq.trans _ (ih (by simp))
      apply drop_duplicates
      intro z hz
      obtain ⟨y,m,e⟩ := List.mem_map.mp hz
      exact List.mem_map.mpr ⟨(a,y),List.mem_product.mpr ⟨List.mem_cons_self,m⟩,e⟩

theorem axis_eq {A : Type} [DecidableEq A] (a : Index A) :
    Rows.axis (MatrixWork.axis a) = unary a.items.length := by
  unfold Rows.axis unary codeList
  apply congrArg seq
  apply List.ext_getElem
  · simp [MatrixWork.axis]
  intro i hi _
  simp only [List.length_map,MatrixWork.axis] at hi
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  exact congrArg W.nat (List.get_idxOf a.distinct ⟨i,hi⟩)

theorem matrix_first {A B C D : Type} (a : Index A) (b : Index B) (c : Index C)
    (d : Index D) (f : C → W) (inj : Function.Injective f)
    (positive : 0 < (a.prod ((b.prod c).prod d)).items.length) :
    distinctList ((a.prod ((b.prod c).prod d)).items.map (fun q => f q.2.1.2)) =
      c.items.map f := by
  simp only [Index.prod,List.length_product] at positive
  simp only [Index.prod]
  have an : a.items ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_mul_pos_right positive)
  have bn : b.items ≠ [] := List.ne_nil_of_length_pos
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left positive)))
  have dn : d.items ≠ [] := List.ne_nil_of_length_pos
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left positive))
  rw [product_right a.items ((b.items ×ˢ c.items) ×ˢ d.items) (fun q => f q.1.2) an,product_left (b.items ×ˢ c.items) d.items (fun q => f q.2) dn,
    product_right _ _ f bn,keep_nodup _ (c.distinct.map inj)]

open FlowShop.Game FlowShop.Game.Projection
open MatrixWork (Source)
section
variable {E X Y H S I J : Type} {t N : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
  [NeZero N] (s : Source G B (Fin N))

def summary : W :=
  .pair (.nat s.edges.items.length) (.pair (.nat s.paths.size)
    (codeList (packetAt s) (List.range s.count)))

theorem first_stage (j : ℕ) :
    (packetAt s j).fst = sectionAt s j 0 := by
  rw [packetAt,codeList,List.range_eq_range',List.range'_succ,List.map_cons,seq,W.fst]

theorem key_entry (j : ℕ) :
    (base0 (packetAt s j)).snd = mark s.coords (s.job j).2.2.1.1.2.2 := by
  rw [base0,first_stage,sectionAt,W.snd,W.fst]
  refine (mark_snd s.coords (s.data.base j 0)).trans ?_
  apply congrArg (mark s.coords)
  funext i
  simp only [Source.data,Source.node,MatrixWork.stepAt,MatrixWork.packedRow]

omit [DecidableEq X] in
theorem pull_jobs {C : Type} (f : SharpFlow.Tests.Job G B (SharpFlow.Tests.Start G B) (Fin N)
    MatrixWork.Port MatrixWork.Port → C) :
    (List.range s.count).map (fun j => f (s.job j)) = s.items.items.map f := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range]
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_range,List.getElem_map]
  simp only [Source.job,MatrixWork.get,List.getElem_toArray,Nat.mod_eq_of_lt hi]

theorem keys_eq :
    keys (codeList (packetAt s) (List.range s.count)) = codeList (mark s.coords) s.marks.items := by
  rw [keys,codeList_read,List.map_map]
  simp only [Function.comp_def,key_entry]
  rw [pull_jobs s (fun q => mark s.coords q.2.2.1.1.2.2)]
  unfold codeList
  apply congrArg seq
  let b := Index.field (t+1)
  let c := s.marks
  let z := MatrixWork.words (Index.fin (2^13)) t
  let d := (((MatrixWork.seeds (t+1) s.coords).prod s.seeds).prod z).prod z
  let e := (MatrixWork.seeds (t+1) s.pins).prod ((b.prod c).prod d)
  have h : 0 < (s.edges.prod e).items.length := by
    have qt : 0 < s.count := zero_lt_two.trans_le s.two
    change 0 < ((s.edges.prod e).items.map (MatrixWork.packJob G B (Fin N))).length at qt
    rwa [List.length_map] at qt
  have hn : s.edges.items ≠ [] := by
    intro he
    simp [Index.prod,he] at h
  have he : 0 < e.items.length := by
    simp only [Index.prod,List.length_product] at h
    exact Nat.pos_of_mul_pos_left h
  simp only [Source.items,MatrixWork.jobs,Index.via,List.map_map]
  change distinctList ((s.edges.items ×ˢ e.items).map (fun z => mark s.coords z.2.2.1.2)) = _
  rw [product_right s.edges.items e.items (fun z => mark s.coords z.2.1.2) hn]
  exact matrix_first (MatrixWork.seeds (t+1) s.pins) b c d (mark s.coords) (mark_inj s.coords) he

theorem rebuild_eq : rebuild (summary s) = raw s := by
  have h : (codeList (packetAt s) (List.range s.count)).fst = packetAt s 0 := by
    have hs : 0 < s.count := zero_lt_two.trans_le s.two
    generalize s.count = l at hs ⊢
    cases l with
    | zero => omega
    | succ l => rw [codeList,List.range_eq_range',List.range'_succ,List.map_cons,seq,W.fst]
  have tail : (packetAt s 0).snd.list.length = t := by
    rw [packetAt,codeList,List.range_eq_range',List.range'_succ,List.map_cons,seq,W.snd,
      list_seq,List.length_map,List.length_range']
  simp only [rebuild,summary,keys_eq,h,base0,first_stage,sectionAt,
    show ∀ a b : W, (a.pair b).snd = b from fun _ _ => rfl,
    show ∀ a b : W, (a.pair b).fst = a from fun _ _ => rfl]
  rw [raw,header,show s.data.layout = MatrixWork.axis (MatrixWork.optional s.coords) from rfl,axis_eq]
  simp only [ord,tail,Rows.row,codeList_read,List.length_map,List.length_range,
    MatrixWork.axis,MatrixWork.optional,List.length_cons]
  rfl
end
end Project
end SharpFlow.RoutePoly
