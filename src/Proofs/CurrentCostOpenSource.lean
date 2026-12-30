import CurrentCostOpenBuild
import CurrentCostOpenBounds
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

abbrev rawLit := codePair W.nat W.bit
abbrev rawTriple := codePair rawLit (codePair rawLit rawLit)
def rawClause : Clause → W
  | .empty => .pair (.nat 0) .nil
  | .one u => .pair (.nat 1) (rawLit u)
  | .two u v => .pair (.nat 2) (W.pair (rawLit u) (rawLit v))
  | .three u v z => .pair (.nat 3) (rawTriple (u,v,z))
def formula := codeList rawClause
def posP := P.pair (.lit 0) (.flag false)
def negP := P.pair (.lit 0) (.flag true)
def tautP := posP.pair (negP.pair posP)
def copy3 (a : P) := a.pair (a.pair a)

def padP (c : P) :=
  (c.test 0).branch ((copy3 posP).two (copy3 negP)) <|
  (c.test 1).branch (copy3 c.r).one <|
  (c.test 2).branch (c.r.l.pair (c.r.r.pair c.r.r)).one c.r.one
def repeated := P.arg.flat (padP P.arg.r)
def withTaut := tautP.pair repeated
def firstCol := withTaut.map P.arg.r.l
def secondCol := withTaut.map P.arg.r.r.l
def thirdCol := withTaut.map P.arg.r.r.r
def sourceArray := firstCol.pair (secondCol.pair thirdCol)

theorem repeated_at (n : Nat) (xs : List Clause) :
    repeated.go n (formula xs) = codeList rawTriple (xs.flatMap triples) := by
  have h : P.arg.go n (formula xs) = codeList rawClause xs := rfl
  unfold repeated
  apply flat_at h
  intro u
  cases u <;> rfl

theorem withTaut_at (n : Nat) (xs : List Clause) :
    withTaut.go n (formula xs) = codeList rawTriple (adapt xs) := by
  rw [withTaut,P.go,repeated_at]
  rfl

theorem read_column (xs : List Clause) (f : Triple → Lit) :
    codeList rawLit ((adapt xs).map f) =
      rawC (n:=countRows xs) (fun i => f (columnAt xs i)) := by
  unfold codeList rawC codeArray
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn]
    rfl
  · intro p h h'
    rw [List.getElem_map,List.getElem_map,List.getElem_ofFn]
    simp only [columnAt_eq,List.get_eq_getElem]

theorem sourceArray_at (xs : List Clause) :
    sourceArray.go (countRows xs) (formula xs) = codeInput (input xs) := by
  have h := withTaut_at (countRows xs) xs
  have a : firstCol.go (countRows xs) (formula xs) = codeList rawLit
      ((adapt xs).map Prod.fst) := map_at h (fun _ => rfl)
  have b : secondCol.go (countRows xs) (formula xs) = codeList rawLit
      ((adapt xs).map (fun y => y.2.1)) := map_at h (fun _ => rfl)
  have c : thirdCol.go (countRows xs) (formula xs) = codeList rawLit
      ((adapt xs).map (fun y => y.2.2)) := map_at h (fun _ => rfl)
  rw [sourceArray,P.go,P.go,a,b,c,read_column,read_column,read_column]
  rfl

/-- Both passes are fixed programs over generic words. The header of
the second pass is the size of an actual list produced by the first. -/
structure Algorithm where
  header : P
  program : P
def Algorithm.eval (p : Algorithm) (w : W) : W :=
  p.program.go (p.header.go 0 w).list.length w

theorem rows_header (xs : List Clause) :
    (repeated.go 0 (formula xs)).list.length = countRows xs := by
  rw [repeated_at,codeList_read,List.length_map]
  rfl

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
