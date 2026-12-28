import CurrentCostOpenProgram

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

open Code

def rename : Code Input (Pair Compact (Pair Compact Compact)) :=
  let l : Code Input Column := .left
  let m : Code Input Column := .thenDo .right .left
  let r : Code Input Column := .thenDo .right .right
  let pool := join (join (apply .names l) (apply .names m)) (apply .names r)
  pair (apply .number (pair pool l)) (pair (apply .number (pair pool m))
    (apply .number (pair pool r)))

def normalize : Code Input Data :=
  thenDo rename (pair (apply .colA left) (pair (apply .colB right) (apply .colC left)))

def makeNodes : Code Data (Vec Site) :=
  let counts : Code (Pair Data V) (Vec Loc) :=
    Code.keep (apply .places left) (apply .same reg)
  let stars : Code (Pair Data V) (Vec Site) :=
    flat (apply .bars counts) (apply .star (pair (thenDo left right) right))
  join (flat (apply .vars reg) stars) (flat (apply .clauses reg) (apply .clause right))

variable {n : Nat}
theorem nodes_ok (i j k : Col n) :
    makeNodes.eval n (i,j,k) = nodes i j k := rfl

section
variable {A : Shape}

def fetch (r : Code A Data) (s : Code A Site) (e : Code A Ev) : Code A Site :=
  apply .neighbour (pair (apply .countAt (pair r s)) (pair (apply .slotAt (pair r s))
    (pair (apply .placeAt (pair r (pair s e))) (pair s e))))

def events (r : Code A Data) (s : Code A Site) : Code A (Vec Ev) :=
  apply .events (pair r (apply .frame (pair r (pair (apply .countAt (pair r s)) s))))

def inspectPort (r : Code A Data) (s : Code A Site) (e : Code A Ev) : Code A Bit :=
  let y := fetch r s e
  let b := apply .alive (pair (apply .countAt (pair r y)) y)
  apply .check (pair s (pair e (pair y (pair b (pair (events r y) (fetch r y e))))))
end

def makeArrows : Code Data (Vec Record) :=
  let r : Code (Pair (Pair Data Site) Ev) Data := thenDo left left
  let x : Code (Pair (Pair Data Site) Ev) Site := thenDo left right
  let atX := Code.keep (events (A:=Pair Data Site) left right) (inspectPort r x right)
  flat makeNodes (Code.map atX (apply .edge (pair x (pair (fetch r x right) right))))

theorem arrows_ok (i j k : Col n) :
    makeArrows.eval n (i,j,k) = arrows i j k := by
  change (nodes i j k).flatMap (fun x =>
    ((pattern i j k (probe i j k x .empty).1.2.1).filter (fun a => (inspect i j k x a).1.1)).map
      (fun a => (inspect i j k x a).1.2)) = _
  simp only [probe_frame,inspect_test,inspect_edge]
  rfl

def axes : Code Data (Vec Axis) :=
  apply .dedup (flat makeNodes (apply .copies right))

theorem axes_ok (i j k : Col n) :
    axes.eval n (i,j,k) = indices i j k := (copies i j k).1

def rowsProgram : Code (Pair (Vec Record) (Vec Axis)) Image :=
  let row : Code (Pair (Pair (Vec Record) (Vec Axis)) Axis) (Vec Num) :=
    Code.map (thenDo left right)
      (apply .cell (pair (thenDo left (thenDo left left)) (pair (thenDo left right) right)))
  Code.map right row

def matrix : Code Data Image := thenDo (pair makeArrows axes) rowsProgram
def reduction : Code Input Image := thenDo normalize matrix

theorem matrix_ok (i j k : Col n) :
    matrix.eval n (i,j,k) = (emit i j k).1 := by
  change rowsProgram.eval n (makeArrows.eval n (i,j,k),axes.eval n (i,j,k)) = _
  rw [arrows_ok,axes_ok,(emit_spec i j k).1]
  change (indices i j k).map (fun x =>
    (indices i j k).map (fun y => (cell (arrows i j k) x y).1)) = _
  simp only [cell_value,materialize]

theorem reduction_ok (a b c : Column n) :
    reduction.eval n (a,b,c) = (transform a b c).1 := by
  let xs := pool a b c
  exact matrix_ok (n:=n) (x₁ (column xs a)) (x₂ (column xs b) (column xs c))
    (x₃ (width n) n)

#print axioms reduction_ok

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
