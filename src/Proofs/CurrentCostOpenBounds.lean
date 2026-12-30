import CurrentCostOpenHardness
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work


variable {n : Nat}

/-- The dimension index is carried by an explicit column and never
extracted from a variable name. Every enumerated range is charged to
materialized records. -/
theorem extents (a : Column n) (r : Data n) (xs : List (Loc n)) :
    (Instr.names.eval n a).length = n+1 ∧
    M n ≤ 10*(n+1) ∧ N n+1 ≤ 7*(n+1) ∧
    (Instr.vars.eval n r).length = M n ∧
    (Instr.clauses.eval n r).length = N n+1 ∧
    (Instr.places.eval n r).length = 3*(N n+1) ∧
    (Instr.bars.eval n xs).length = 29*xs.length+1 := by
  rcases r with ⟨i,j,k⟩
  refine ⟨?_,?_,?_,allFin_length _,allFin_length _,Sparse.places_length,
    Sparse.bars_length _⟩
  · change (List.ofFn (fun i => (a i).1)).length = n+1
    rw [List.length_ofFn]
  · unfold M width; omega
  · unfold N width; omega

/-- Fixed expansions have bounded fan-out on *all* input records. -/
theorem local_extents (v : V n) (b : Bar) (z : Z n) (x y : Site n)
    (r : Data n) (f : Row n) (e : Ev n) :
    (Instr.star.eval n (v,b)).length = 3 ∧
    (Instr.clause.eval n z).length = 10 ∧
    (Instr.copies.eval n x).length = 3 ∧
    (Instr.events.eval n (r,f)).length ≤ 4 ∧
    (Instr.edge.eval n (x,y,e)).2 ≤ 4 := by
  rcases r with ⟨i,j,k⟩
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · cases f <;> simp [Instr.eval,pattern]
  · cases e <;> simp [Instr.eval,duration]

/-- Inverse occurrence numbers can be arbitrarily large. The actual
index operation stops at the end of the materialized list. -/
theorem scan_bounds (u : Column n) (xs : List Nat) (i j k : Col n)
    (x : Site n) (e : Ev n) :
    (columnRun xs u).2 ≤ (n+1)*(xs.length+2)+(n+1) ∧
    (qRun i j k x).2 + (sRun i j k x).2 + (zRun i j k x e).2 ≤ 189*(n+1) := by
  have h := probe_cost i j k x e
  simp only [probe,total,N,width] at h
  refine ⟨col_cost _ _,?_⟩
  omega

theorem table_scans (n : Nat) (xs : List Index) (rs : Records)
    (x y : Index) :
    (Instr.dedup.eval n xs) = (unique xs).1 ∧
    (unique xs).2 ≤ xs.length*xs.length ∧
    (Instr.cell.eval n (rs,x,y)) = (cell rs x y).1 ∧
    (cell rs x y).2 ≤ 2*rs.length + rs.length*rs.length +
      rs.length*(rs.length+1) + rs.length + 1 :=
  ⟨rfl,(unique_spec _).2,rfl,cell_cost rs x y le_rfl⟩

/-- The record count includes the adapter from 0--3 literals per clause.
The arithmetic subexpressions of the fixed program are straight-line. -/
theorem full_cost (xs : List Clause) :
    let u := input xs
    ∃ (d : Nat) (Q : Array2 d), d ≤ 5781*(2*xs.length+1) ∧ FiniteBalanced Q ∧
      reduction.eval (countRows xs) u = rows Q ∧
      (loadInput xs).2 + (transform u.1 u.2.1 u.2.2).2 ≤
        5*xs.length+2 + 873*(4384*(2*xs.length+1))^4 ∧
      (SAT xs → Opt Q 6) ∧ (¬SAT xs → Opt Q 8) := by
  intro u
  obtain ⟨d,Q,dim,b,e,w,y,no⟩ := gap_map xs
  exact ⟨d,Q,dim,b,e,Nat.add_le_add (load_ok xs).2 w,y,no⟩

/-- The graph labels have a numerical polynomial bound even though
the original variable names may be arbitrarily large. -/
def radius (n : Nat) := 20*(total (N n)+1)
def barBudget (n : Nat) := 4*pack (radius n) (radius n)+3
def serial (n : Nat) := pack 3 (pack (radius n) (pack (barBudget n) (radius n)))

theorem pack_mono {x y u v : Nat} (a : x ≤ u) (b : y ≤ v) : pack x y ≤ pack u v :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add a b) (Nat.add_le_add a b)) a

theorem le_pack₁ (x y : Nat) : x ≤ pack x y := Nat.le_add_left _ _

theorem packed_bar {q : Nat} {b : Bar} (size : q ≤ total (N n))
    (ok : Sparse.valid q b) : barId b ≤ barBudget n := by
  have a : 16*q ≤ radius n := by unfold radius; omega
  have t := le_pack₁ (radius n) (radius n)
  unfold barBudget
  cases b with
  | main r =>
    simp only [Sparse.valid,Sparse.links,Sparse.steps] at ok
    simp only [barId]
    omega
  | arm u f =>
    simp only [Sparse.valid,Sparse.steps] at ok
    simp only [barId,digit]
    split <;> omega
  | occ u r =>
    simp only [Sparse.valid] at ok
    have big : 4 ≤ radius n := by unfold radius; omega
    simp only [barId]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (pack_mono (by omega) (by omega))) _

theorem live_label (i j k : Col n) (x : Site n) (hx : Sparse.live i j k x) :
    Construction.number x ≤ serial n := by
  have lim : M n ≤ radius n ∧ N n+1 ≤ radius n ∧ 4 ≤ radius n := by
    simp only [radius,total,M,N,width]
    omega
  have vlim (v : V n) : v.val ≤ radius n := (Nat.le_of_lt v.isLt).trans lim.1
  have clim (c : Z n) : c.val ≤ radius n := (Nat.le_of_lt c.isLt).trans lim.2.1
  unfold serial
  cases x with
  | center v b =>
    simp only [Construction.number]
    exact pack_mono (by decide) (pack_mono (vlim v)
      ((packed_bar (n:=n) (count_le i j k v) hx).trans (le_pack₁ _ _)))
  | leaf v b f =>
    have df : digit f ≤ radius n := by unfold digit; split <;> omega
    simp only [Construction.number]
    exact pack_mono (by decide) (pack_mono (vlim v)
      (pack_mono (packed_bar (n:=n) (count_le i j k v) hx) df))
  | path c p d =>
    have pf : p.val ≤ barBudget n := by unfold barBudget; omega
    have hd : d ≤ 2 := hx
    simp only [Construction.number]
    exact pack_mono (by decide) (pack_mono (clim c) (pack_mono pf (by omega)))
  | clause c =>
    simp only [Construction.number]
    exact pack_mono le_rfl ((clim c).trans (le_pack₁ _ _))

theorem labels (i j k : Col n) :
    (∀ y ∈ axes.eval n (i,j,k), y.1.2 ≤ serial n) ∧
    (∀ r ∈ makeArrows.eval n (i,j,k),
      r.1.1 ≤ serial n ∧ r.1.2 ≤ serial n ∧ r.2 ≤ 4) := by
  rw [axes_ok,arrows_ok]
  constructor
  · intro y hy
    rw [indices,(distinct_spec _).2.2,List.mem_flatMap] at hy
    obtain ⟨x,hx,mem⟩ := hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact live_label i j k x (nodes_spec.mp hx)
  · intro r hr
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    have ok := (List.mem_filter.mp he).2
    simp only [Sparse.test,decide_eq_true_eq] at ok
    exact ⟨live_label i j k x (nodes_spec.mp hx),
      live_label i j k _ ok.2.2.1,by change duration e ≤ 4; cases e <;> simp [duration]⟩

#print axioms full_cost
#print axioms labels

theorem scratch (i j k : Col n) :
    (makeNodes.eval n (i,j,k)).length ≤ 1927*(n+1) ∧
    (axes.eval n (i,j,k)).length ≤ 5781*(n+1) ∧
    (makeArrows.eval n (i,j,k)).length ≤ 7708*(n+1) := by
  rw [nodes_ok,axes_ok,arrows_ok,Sparse.nodes_length]
  have b : Sparse.nodeBound (M n) (N n) ≤ 1927*(n+1) := by
    unfold Sparse.nodeBound M N width
    omega
  exact ⟨b,(Sparse.indices_size i j k).2.trans (by omega),
    (Sparse.arrows_size i j k).trans (by omega)⟩

/-- Run the actual metered table implementation, including input
normalization. The first projection agrees with the fixed program. -/
def finishInput (arg : Σ n, Input n) : Timed Dense :=
  transform arg.2.1 arg.2.2.1 arg.2.2.2

def run (xs : List Clause) : Timed Dense :=
  let t := finishInput (loadInput xs).1
  (t.1,(loadInput xs).2+t.2)

theorem stages (xs : List Clause) :
    run xs = (reduction.eval (countRows xs) (input xs),
      (loadInput xs).2 + (transform (input xs).1 (input xs).2.1 (input xs).2.2).2) := by
  rw [run,(load_ok xs).1]
  exact congrArg (fun a => (a, (loadInput xs).2 +
    (transform (input xs).1 (input xs).2.1 (input xs).2.2).2))
      (reduction_ok (input xs).1 (input xs).2.1 (input xs).2.2).symm

theorem run_eval (xs : List Clause) :
    (run xs).1 = reduction.eval (countRows xs) (input xs) := by
  exact congrArg Prod.fst (stages xs)

theorem run_ok (xs : List Clause) :
    ∃ (d : Nat) (Q : Array2 d), d ≤ 5781*(2*xs.length+1) ∧ FiniteBalanced Q ∧
      (run xs).1 = rows Q ∧
      (run xs).2 ≤ 5*xs.length+2 + 873*(4384*(2*xs.length+1))^4 ∧
      (SAT xs → Opt Q 6) ∧ (¬SAT xs → Opt Q 8) := by
  obtain ⟨d,Q,dim,b,e,w,y,no⟩ := full_cost xs
  refine ⟨d,Q,dim,b,(run_eval xs).trans e,?_,y,no⟩
  rw [stages]
  exact w

/-- The metered pipeline provides a reduction in any implementation
of the finite table operations and the generic model closures. -/
theorem run_poly {m : Model} {j : Dense → Bool} (fast : Judge m j) :
    m.languages (fun xs => j (run xs).1) := by
  simp only [run_eval]
  exact decision_poly fast

#print axioms run_ok
#print axioms run_poly

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
