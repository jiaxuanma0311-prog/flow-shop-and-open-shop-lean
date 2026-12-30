import CurrentCostOpenNodes
import CurrentCostOpenCols
import CurrentCostOpenProbe
import CurrentCostOpenCell
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b : P}
variable {A B : Type} {f : A → W} {g : B → W} {xs : List A}

theorem map_at {t : A → B} (h : a.go n x = codeList f xs)
    (ok : ∀ u, b.go n (.pair x (f u)) = g (t u)) :
    (a.map b).go n x = codeList g (xs.map t) := by
  simp only [P.go,h,codeList,list_seq,List.map_map,Function.comp_def,ok]

theorem flat_at {t : A → List B} (h : a.go n x = codeList f xs)
    (ok : ∀ u, b.go n (.pair x (f u)) = codeList g (t u)) :
    (a.flat b).go n x = codeList g (xs.flatMap t) := by
  simp only [P.go,h,codeList,list_seq,List.flatMap_map,Function.comp_def,ok,List.map_flatMap]

theorem keep_at {t : A → Bool} (h : a.go n x = codeList f xs)
    (ok : ∀ u, b.go n (.pair x (f u)) = .bit (t u)) :
    (a.keep b).go n x = codeList f (xs.filter t) := by
  simp only [P.go,h,codeList,list_seq,List.filter_map,Function.comp_def,ok,W.ok]

theorem cat_at {ys : List A} (h : a.go n x = codeList f xs) (j : b.go n x = codeList f ys) :
    (a.cat b).go n x = codeList f (xs++ys) := by
  simp only [P.go,h,j,codeList,list_seq,List.map_append]

def starsP (d : P) :=
  (barsP (usedP d P.arg.r)).flat (star P.arg.l.r P.arg.r)

def nodesP (d : P) :=
  ((P.rangeN 8 10).flat (starsP (P.arg.l.bind d))).cat
    ((P.rangeN 6 7).flat (clause P.arg.r))

variable {i j k : Col n}
theorem stars_at {v : V n} (h : a.go n x = dat (i,j,k)) :
    (starsP (P.arg.l.bind a)).go n (.pair x (idx v)) =
      codeList codeNode (stars i j k v) := by
  have hv : (P.arg.l.bind a).go n (.pair x (idx v)) = dat (i,j,k) := h
  have hr : P.arg.r.go n (.pair x (idx v)) = idx v := rfl
  have hu := used_at hv hr
  have hb : ((usedP (P.arg.l.bind a) P.arg.r).go n (.pair x (idx v))).list.length =
      count i j k v := by simp [hu,count]
  unfold starsP stars
  exact flat_at (bars_at hb) (fun _ => rfl)

theorem nodes_at (h : a.go n x = dat (i,j,k)) :
    (nodesP a).go n x = codeList codeNode (nodes i j k) := by
  have vs : (P.rangeN 8 10).go n x = codeList idx (allFin (M n)) := by
    rw [P.go,codeList,enum,show 8*n+10 = M n by unfold M width;omega]
  have zs : (P.rangeN 6 7).go n x = codeList idx (allFin (N n+1)) := by
    rw [P.go,codeList,enum,show 6*n+7 = N n+1 by unfold N width;omega]
  unfold nodesP nodes
  apply cat_at
  · apply flat_at vs
    intro v
    exact stars_at h
  · apply flat_at zs
    intro z
    exact clause_at (a:=P.arg.r) (x:=.pair x (idx z)) rfl

def indicesP (d : P) := ((nodesP d).flat (copiesP P.arg.r)).dedup
theorem indices_at (h : a.go n x = dat (i,j,k)) :
    (indicesP a).go n x = codeList ax (indices i j k) := by
  have hr (s : Site n) : P.arg.r.go n (.pair x (codeNode s)) = codeNode s := rfl
  have hz := flat_at (nodes_at h) (fun s => copies_at (hr s))
  unfold indicesP
  rw [P.go,hz,codeList_read,map_distinct injAx]
  rfl

def poolP := ((namesP P.arg.l).cat (namesP P.arg.r.l)).cat (namesP P.arg.r.r)
def normalizeP :=
  let u := numberP poolP P.arg.l
  let v := numberP poolP P.arg.r.l
  let z := numberP poolP P.arg.r.r
  (finalCol (leftP u) false).pair
    ((finalCol (midP v z) false).pair (finalCol endP true))

abbrev codeInput {m : Nat} := codePair (@rawC m) (codePair (@rawC m) (@rawC m))
theorem norm_at (u v z : Column n) :
    normalizeP.go n (codeInput (u,v,z)) =
      dat (x₁ (column (pool u v z) u),x₂ (column (pool u v z) v) (column (pool u v z) z),
        x₃ (width n) n) := by
  let inp := codeInput (u,v,z)
  have l : P.arg.l.go n inp = rawC u := rfl
  have m : P.arg.r.l.go n inp = rawC v := rfl
  have r : P.arg.r.r.go n inp = rawC z := rfl
  have hp : poolP.go n inp = codeList W.nat (pool u v z) :=
    cat_at (cat_at (names_at l) (names_at m)) (names_at r)
  have u1 := number_at hp l
  have v1 := number_at hp m
  have z1 := number_at hp r
  have a1 := col_at (n:=n) (colA (column (pool u v z) u)) false (left_at u1)
  have b1 := col_at (n:=n) (colB (column (pool u v z) v) (column (pool u v z) z)) false
    (mid_at v1 z1)
  have c1 := col_at (x:=inp) (n:=n) (a:=endP) (colC (width n) n) true end_at
  unfold normalizeP
  dsimp only
  rw [P.go,P.go]
  change W.pair (P.go n _ inp) (W.pair (P.go n _ inp) (P.go n _ inp)) = _
  rw [a1,b1,c1]
  rfl

def rowsP := P.arg.r.map (P.arg.l.r.map (cellP P.arg.l.l.l P.arg.l.r P.arg.r))
theorem rows_at (rs : Records) (ys : List Index) :
    rowsP.go n (.pair (codeList recd rs) (codeList ax ys)) = codeList (codeList W.nat)
      (ys.map (fun u => ys.map (fun v => (cell rs u v).1))) := by
  unfold rowsP
  apply map_at (f:=ax) rfl
  intro u
  apply map_at (f:=ax) rfl
  intro v
  apply cell_at <;> rfl

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
