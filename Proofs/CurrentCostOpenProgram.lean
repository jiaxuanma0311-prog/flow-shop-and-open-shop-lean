import CurrentCostOpen

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

/-- A straight-line register language with bounded comprehensions.
There are no function arguments, arbitrary constants, general folds,
or subroutine oracles. A program is fixed before its input size n.
Finite functions in registers are indexed arrays. -/
abbrev Shape := Nat → Type
abbrev Pair (A B : Shape) : Shape := fun n => A n × B n
abbrev Vec (A : Shape) : Shape := fun n => List (A n)
abbrev Num : Shape := fun _ => Nat
abbrev Bit : Shape := fun _ => Bool
abbrev Input := Pair Column (Pair Column Column)
abbrev M (n : Nat) := 2*(width n+n+2)
abbrev N (n : Nat) := 2*n+1+(width n+n+2)
abbrev Compact : Shape := fun n => Cl n → Literal (width n)
abbrev Col : Shape := fun n => Cl (N n) → Var (M n)
abbrev Data := Pair Col (Pair Col Col)
abbrev V : Shape := fun n => Var (M n)
abbrev Z : Shape := fun n => Cl (N n)
abbrev Loc : Shape := fun n => Place (N n)
abbrev Site : Shape := fun n => Node (M n) (N n)
abbrev Ev : Shape := fun n => Event (V n) (Z n)
abbrev Row : Shape := fun n => Frame (V n) (Z n)
abbrev Axis : Shape := fun _ => Index
abbrev Record : Shape := fun _ => Edge × Nat
abbrev Image := Vec (Vec Num)

/-- Fixed record operations. Scans only traverse arrays already
present, ranges are bounded by the number of input clauses or the
length of an occurrence list. Raw variable names are only compared. -/
inductive Instr : Shape → Shape → Type 1
  | names : Instr Column (Vec Num)
  | number : Instr (Pair (Vec Num) Column) Compact
  | colA : Instr Compact Col
  | colB : Instr (Pair Compact Compact) Col
  | colC : Instr Compact Col
  | vars : Instr Data (Vec V)
  | clauses : Instr Data (Vec Z)
  | places : Instr Data (Vec Loc)
  | same : Instr (Pair (Pair Data V) Loc) Bit
  | bars : Instr (Vec Loc) (Vec (fun _ => Bar))
  | star : Instr (Pair V (fun _ => Bar)) (Vec Site)
  | clause : Instr Z (Vec Site)
  | countAt : Instr (Pair Data Site) Num
  | slotAt : Instr (Pair Data Site) Num
  | placeAt : Instr (Pair Data (Pair Site Ev)) Loc
  | alive : Instr (Pair Num Site) Bit
  | frame : Instr (Pair Data (Pair Num Site)) Row
  | neighbour : Instr (Pair Num (Pair Num (Pair Loc (Pair Site Ev)))) Site
  | events : Instr (Pair Data Row) (Vec Ev)
  | check : Instr (Pair Site (Pair Ev (Pair Site (Pair Bit (Pair (Vec Ev) Site))))) Bit
  | edge : Instr (Pair Site (Pair Site Ev)) Record
  | copies : Instr Site (Vec Axis)
  | dedup : Instr (Vec Axis) (Vec Axis)
  | cell : Instr (Pair (Vec Record) (Pair Axis Axis)) Num

/-- The only table queries at a port are a count, an occurrence rank
and the inverse rank. They use the explicit list scans in RunOpenQueries. -/
def Instr.eval {A B : Shape} : Instr A B → ∀ n, A n → B n
  | .names,_,u => Named.names u
  | .number,_,(xs,u) => column xs u
  | .colA,_,u => x₁ u
  | .colB,_,(u,v) => x₂ u v
  | .colC,n,_ => x₃ (width n) n
  | .vars,n,_ => allFin (M n)
  | .clauses,n,_ => allFin (N n+1)
  | .places,n,_ => Sparse.places (N n)
  | .same,_,(((i,j,k),v),p) => decide (whereAt i j k p = v)
  | .bars,_,xs => Sparse.bars xs.length
  | .star,_,(v,b) => [.center v b,.leaf v b false,.leaf v b true]
  | .clause,n,c => clauseNodes (M n) c
  | .countAt,_,((i,j,k),s) => (qRun i j k s).1
  | .slotAt,_,((i,j,k),s) => (sRun i j k s).1
  | .placeAt,_,((i,j,k),s,e) => (zRun i j k s e).1
  | .alive,_,(q,s) => decide (Sparse.alive q s)
  | .frame,_,((i,j,k),q,s) => shape i j k q s
  | .neighbour,_,(q,t,p,s,e) => other q t p s e
  | .events,_,((i,j,k),f) => pattern i j k f
  | .check,_,(x,e,y,b,es,z) => decide (side x = false ∧ side y = true ∧ b = true ∧
      e ∈ es ∧ z = x ∧ duration e = weight x y ∧ duration e = weight y x ∧ 0 < duration e)
  | .edge,_,(s,t,e) => ((Construction.number s, Construction.number t),duration e)
  | .copies,_,s => (allFin 3).map (fun p => ((side s,Construction.number s),p))
  | .dedup,_,xs => (unique xs).1
  | .cell,_,(rs,x,y) => (Work.cell rs x y).1

inductive Code : Shape → Shape → Type 1
  | reg {A} : Code A A
  | left {A B} : Code (Pair A B) A
  | right {A B} : Code (Pair A B) B
  | thenDo {A B C} : Code A B → Code B C → Code A C
  | apply {A B C} : Instr B C → Code A B → Code A C
  | pair {A B C} : Code A B → Code A C → Code A (Pair B C)
  | join {A B} : Code A (Vec B) → Code A (Vec B) → Code A (Vec B)
  | map {A B C} : Code A (Vec B) → Code (Pair A B) C → Code A (Vec C)
  | flat {A B C} : Code A (Vec B) → Code (Pair A B) (Vec C) → Code A (Vec C)
  | keep {A B} : Code A (Vec B) → Code (Pair A B) Bit → Code A (Vec B)

def Code.eval {A B : Shape} : Code A B → ∀ n, A n → B n
  | .reg,_,x => x
  | .left,_,x => x.1
  | .right,_,x => x.2
  | .thenDo c d,n,x => d.eval n (c.eval n x)
  | .apply i c,n,x => i.eval n (c.eval n x)
  | .pair c d,n,x => (c.eval n x,d.eval n x)
  | .join c d,n,x => c.eval n x ++ d.eval n x
  | .map c d,n,x => (c.eval n x).map (fun y => d.eval n (x,y))
  | .flat c d,n,x => (c.eval n x).flatMap (fun y => d.eval n (x,y))
  | .keep c d,n,x => (c.eval n x).filter (fun y => d.eval n (x,y))

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
