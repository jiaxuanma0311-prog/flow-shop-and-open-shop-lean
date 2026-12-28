import OpenBalanced

/-! Executable enumeration of the operations, with a proof that the
result is the same processing-time matrix used in the gap argument.
All searches are through the explicit lists of vertices or ports. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction
open Padding

deriving instance DecidableEq for Bar
deriving instance DecidableEq for Node
deriving instance DecidableEq for Event

variable {m n : Nat} (i j k : Cl n → Var m)

instance decValid (b : Bar) : Decidable (valid n b) := by
  cases b <;> simp only [valid] <;> infer_instance

instance decLive (x : Node m n) : Decidable (live x) := by
  cases x <;> simp only [live] <;> infer_instance

def test (x : Node m n) (a : Event (Var m) (Cl n)) : Bool :=
  let y := peer x a
  decide (side x = false ∧ side y = true ∧ live y ∧
    a ∈ pattern i j k (frame i j k y) ∧ peer y a = x ∧
    duration a = weight x y ∧ duration a = weight y x ∧ 0 < duration a)

def outgoing (x : Node m n) :=
  ((pattern i j k (frame i j k x)).filter (test i j k x)).map
    (fun a => ((number x,number (peer x a)),duration a))

def arrows := (nodes m n).flatMap (outgoing i j k)

theorem outgoing_size (x : Node m n) : (outgoing i j k x).length ≤ 4 := by
  rw [outgoing,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (frame_bounds i j k _).1

theorem arrows_size : (arrows i j k).length ≤ 4 * nodeBound m n := by
  have aux (xs : List (Node m n)) : (xs.flatMap (outgoing i j k)).length ≤ 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have b := outgoing_size i j k x
      omega
  rw [← nodes_length]
  exact aux _

theorem arrows_spec (e : Edge) (d : Nat) :
    (e,d) ∈ arrows i j k ↔ graph i j k e = d ∧ 0 < d := by
  rw [arrows,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    obtain ⟨src,accept⟩ := List.mem_filter.mp ha
    simp only [test,decide_eq_true_eq] at accept
    obtain ⟨s,t,liveY,dst,back,l,r,p⟩ := accept
    have cert : connected i j k x (peer x a) a :=
      ⟨nodes_spec.mp hx,liveY,by change side x ≠ side (peer x a); simp [s,t],
        src,dst,rfl,back,l,r⟩
    have len := cert.weight_at
    change graph i j k (op x (peer x a)) = duration a at len
    rw [op,if_neg (by simp [s])] at len
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    rw [← u,← v]
    exact ⟨len,p⟩
  · rintro ⟨rfl,p⟩
    obtain ⟨x,y,s,t,h,c⟩ := (net i j k).active i j k p
    let a := (net i j k).label i j k e
    have fwd : peer x a = y := c.forward
    refine ⟨x,nodes_spec.mpr c.left,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨c.src,?_⟩,?_⟩⟩
    · simp only [test,decide_eq_true_eq,fwd]
      exact ⟨s,t,c.right,c.dst,c.back,c.first,c.last,p⟩
    · rw [fwd]
      exact Prod.ext h.symm rfl

def lookup (e : Edge) : Nat :=
  match (arrows i j k).find? (fun r => decide (r.1 = e)) with
  | none => 0
  | some r => r.2

theorem lookup_eq : lookup i j k = graph i j k := by
  funext e
  rw [lookup]
  split
  · rename_i h
    by_cases p : 0 < graph i j k e
    · have hit := (arrows_spec i j k e _).mpr ⟨rfl,p⟩
      exact (List.find?_eq_none.mp h _ hit (by simp)).elim
    · omega
  · rename_i r h
    have eq := List.find?_some h
    simp only [decide_eq_true_eq] at eq
    rw [← eq]
    exact ((arrows_spec i j k r.1 r.2).mp (List.mem_of_find?_eq_some h)).1.symm

def adjacent (z : Vertex) : List Edge :=
  uniqueEdges (((arrows i j k).map Prod.fst).filter
    (fun e => decide ((z.1 = false ∧ z.2 = e.1) ∨ (z.1 = true ∧ z.2 = e.2))))

theorem adjacent_spec (z : Vertex) (e : Edge) :
    e ∈ adjacent i j k z ↔ Touch z e ∧ 0 < graph i j k e := by
  rw [adjacent,mem_unique,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨⟨u,t⟩,h,rfl⟩,a⟩
    obtain ⟨eq,p⟩ := (arrows_spec i j k u t).mp h
    exact ⟨a,eq.symm ▸ p⟩
  · rintro ⟨a,p⟩
    exact ⟨⟨(e,_),(arrows_spec i j k e _).mpr ⟨rfl,p⟩,rfl⟩,a⟩

def getLoad (z : Vertex) :=
  let xs := adjacent i j k z
  if xs = [] then 6 else (xs.map (lookup i j k)).sum

theorem getLoad_eq : getLoad i j k = padLoad i j k := by
  funext z
  let g := net i j k
  let xs := adjacent i j k z
  let ys := g.edgesAt i j k z
  have same (e : Edge) : e ∈ xs ↔ e ∈ ys :=
    (adjacent_spec i j k z e).trans (g.edgesAt_spec i j k).symm
  have eq : xs = [] ↔ ¬ Used i j k z := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [xs,adjacent_spec,Used,not_exists]
  change (if xs = [] then 6 else (xs.map (lookup i j k)).sum) = _
  rw [lookup_eq]
  by_cases h : Used i j k z
  · rw [if_neg (fun e => (eq.mp e) h),on_used i j k h]
    have a := budget id (graph i j k) (graph i j k) xs ys (nodup_unique _)
      (fun _ _ _ _ e => e) (fun e p => (same e).mp p) (fun _ _ => rfl)
    have b := budget id (graph i j k) (graph i j k) ys xs (g.edgesAt_nodup i j k z)
      (fun _ _ _ _ e => e) (fun e p => (same e).mpr p) (fun _ _ => rfl)
    exact Nat.le_antisymm a.2 b.2
  · rw [if_pos (eq.mpr h),padLoad,if_neg h]

def makeSquare := table (lookup i j k) (getLoad i j k)

theorem makeSquare_eq : makeSquare i j k = square i j k := by
  rw [makeSquare,lookup_eq,getLoad_eq,square]

end FlowShop.OpenShop.Global.Assembly.Construction
