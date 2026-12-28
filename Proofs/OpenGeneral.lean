import RunOpenBijection

/- Finite graphs are represented by zero-extended integer matrices.
   A vertex tag distinguishes the two sides. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Six
open Padding
open Sparse

structure Graph (P : Matrix) where
  vertices : List Vertex
  distinct : vertices.Nodup
  support : ∀ v e, Touch v e → 0 < P e → v ∈ vertices
  adjacent : Vertex → List Edge
  simple : ∀ v, (adjacent v).Nodup
  incidence : ∀ v e, e ∈ adjacent v ↔ Touch v e ∧ 0 < P e
  bounds : ∀ v ∈ vertices, 3 ≤ ((adjacent v).map P).sum ∧
    ((adjacent v).map P).sum ≤ 6 ∧ (adjacent v).length + 2 ≤ ((adjacent v).map P).sum

namespace Graph
variable {P : Matrix} (g : Graph P)

/- Nothing is added at vertices outside the support. -/
def fill (z : Vertex) : Nat :=
  if z ∈ g.vertices then ((g.adjacent z).map P).sum else 6

def cells := table P g.fill

def axes : List Index :=
  g.vertices.flatMap (fun z => (allFin 3).map (fun q => (z,q)))

theorem count : g.axes.length = 3*g.vertices.length := by
  unfold axes
  rw [flat_length (d:=3) _ _ (by intro; simp),Nat.mul_comm]

theorem unique : g.axes.Nodup := by
  apply flat_nd _ _ g.distinct
  · intro z
    exact injective_list _ (vars_nd _) (fun _ _ _ _ eq => congrArg Prod.snd eq)
  · intro x y ne u hu v hv eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact ne (congrArg Prod.fst eq)

theorem axes_iff (x : Index) : x ∈ g.axes ↔ x.1 ∈ g.vertices := by
  obtain ⟨z,q⟩ := x
  simp [axes,List.mem_flatMap]

theorem low (z : Vertex) : 3 ≤ g.fill z := by
  by_cases h : z ∈ g.vertices
  · rw [fill,if_pos h]
    exact (g.bounds _ h).1
  · simp [fill,h]

theorem no_parallel {a b : Op} (ha : 0 < cost P g.fill a) (hb : 0 < cost P g.fill b)
    (eq : ends a = ends b ∨ ends a = (ends b).swap) : a = b :=
  ends_simple g.low ha hb eq

theorem present {z b q a} (inc : Inc z b q a) (pos : 0 < cost P g.fill a) :
    z ∈ g.vertices := by
  cases a with
  | old _ _ e => exact g.support z e inc.2.2 pos
  | add v _ t =>
    obtain ⟨rfl,_⟩ := inc
    by_cases h : z ∈ g.vertices
    · exact h
    · simp [cost,fill,h] at pos

theorem contained {x y : Index} (h : 0 < g.cells x y) : x ∈ g.axes ∧ y ∈ g.axes := by
  unfold cells at h
  obtain ⟨a,b,e⟩ := table_pos h
  rw [e] at h
  exact ⟨(g.axes_iff _).mpr (g.present ((coord_iff _ _ _).mp a) h),
    (g.axes_iff _).mpr (g.present ((coord_iff _ _ _).mp b) h)⟩

theorem neighbours {z : Vertex} (h : z ∈ g.vertices) (b : Bool) (q : Fin 3) :
    ∃ xs : List Op, xs.Nodup ∧ xs.length ≤ 4 ∧
      (xs.map (cost P g.fill)).sum = 6 ∧
      ∀ a, a ∈ xs ↔ Inc z b q a ∧ 0 < cost P g.fill a := by
  have eq : g.fill z = ((g.adjacent z).map P).sum := if_pos h
  obtain ⟨_,upper,spare⟩ := g.bounds _ h
  refine ⟨localOps z b q (g.adjacent z) (6-g.fill z),local_nodup _ _ _ (g.simple z) _,?_,?_,
    local_exact (g.incidence z) (g.low z) b q⟩
  · simp only [localOps,List.length_append,List.length_map,List.length_range,eq]
    omega
  · rw [local_sum,eq,Nat.add_sub_of_le upper]

theorem scan_list (x : Index) (hx : x ∈ g.axes) (axis : Bool) :
    ∃ ys : List Index, ys.Nodup ∧ ys.length ≤ 4 ∧
      (ys.map (scan g.cells axis x)).sum = 6 ∧
      ∀ y, y ∈ ys ↔ 0 < scan g.cells axis x y := by
  obtain ⟨xs,nd,len,sum,spec⟩ := g.neighbours ((g.axes_iff _).mp hx) (direction axis x.1) x.2
  have ok : ∀ a ∈ xs, coord axis a = x ∧ 0 < cost P g.fill a := by
    intro a ha
    obtain ⟨d,u⟩ := (spec a).mp ha
    exact ⟨(coord_iff _ _ _).mpr d,u⟩
  let f := coord (!axis)
  have at_y : ∀ a ∈ xs, scan g.cells axis x (f a) = cost P g.fill a := by
    intro a ha
    obtain ⟨d,u⟩ := ok a ha
    rw [← d]
    exact scan_at g.low u axis
  refine ⟨xs.map f,injective_list f nd ?_,by simpa using len,?_,?_⟩
  · intro a ha b hb
    exact slot_injective g.low (ok a ha).2 (ok b hb).2 axis ((ok a ha).1.trans (ok b hb).1.symm)
  · rw [List.map_map,List.map_congr_left (f:=scan g.cells axis x ∘ f) (g:=cost P g.fill) at_y]
    exact sum
  · intro y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      rw [at_y a ha]
      exact (ok a ha).2
    · intro hy
      unfold cells at hy
      obtain ⟨a,d,u,kp⟩ := scan_pos hy
      exact List.mem_map.mpr ⟨a,(spec a).mpr ⟨(coord_iff _ _ _).mp d,kp⟩,u⟩

theorem load_and_degree (x : Index) (hx : x ∈ g.axes) (axis : Bool) :
    (g.axes.map (scan g.cells axis x)).sum = 6 ∧
    (g.axes.filter (fun y => decide (0 < scan g.cells axis x y))).length ≤ 4 := by
  let f := scan g.cells axis x
  let ys := g.axes.filter (fun y => decide (0 < f y))
  obtain ⟨zs,d,a,s,r⟩ := g.scan_list x hx axis
  have same : ∀ y, y ∈ ys ↔ y ∈ zs := by
    intro y
    rw [List.mem_filter,decide_eq_true_eq,r]
    refine ⟨And.right,fun p => ⟨?_,p⟩⟩
    cases axis
    · exact (g.contained p).2
    · exact (g.contained p).1
  have yd : ys.Nodup := g.unique.filter _
  have b := budget id f f ys zs yd (fun _ _ _ _ eq => eq)
    (fun y h => (same y).mp h) (fun _ _ => rfl)
  have c := budget id f f zs ys d (fun _ _ _ _ eq => eq)
    (fun y h => (same y).mpr h) (fun _ _ => rfl)
  have eq : (ys.map f).sum = (zs.map f).sum := Nat.le_antisymm b.2 c.2
  exact ⟨(remove_zero f g.axes).symm.trans (eq.trans s),Nat.le_trans b.1 a⟩

theorem extend {T : Nat} (hT : 6 ≤ T) {s : Edge → Nat} (h : Base P T s) :
    ∃ r, Scheduled g.cells T r := by
  have free : ∀ z, ∃ f, Free P s z T (6-g.fill z) f := by
    intro z
    by_cases u : z ∈ g.vertices
    · rw [fill,if_pos u]
      exact free_slots hT s (g.adjacent z)
        (fun _ t p => (g.incidence _ _).mpr ⟨t,p⟩)
    · exact ⟨fun _ => 0,by simp [Free,fill,u]⟩
  exact table_schedule ⟨_,extend_schedule h (f:=fun z => (free z).choose)
    (fun z => (free z).choose_spec)⟩

theorem restrict {T : Nat} {r} (h : Scheduled g.cells T r) :
    ∃ s, Base P T s := by
  obtain ⟨_,hs⟩ := (schedule_table g.low).mp ⟨_,h⟩
  exact ⟨_,restrict_schedule hs⟩

theorem integer_deadline (T : Nat) (hT : 6 ≤ T) :
    (∃ r, Scheduled g.cells T r) ↔ (∃ s, Base P T s) :=
  ⟨fun ⟨_,h⟩ => g.restrict h, fun ⟨_,h⟩ => g.extend hT h⟩

#print axioms count
#print axioms unique
#print axioms no_parallel
#print axioms load_and_degree
#print axioms integer_deadline

end Graph
end FlowShop.OpenShop.Global.Assembly.Construction.Six
