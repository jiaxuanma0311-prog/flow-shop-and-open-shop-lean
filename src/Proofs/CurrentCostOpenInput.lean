import CurrentCostOpenProgram
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

/-- Standard signed clauses with up to three literals. A natural-number
name can be given in binary. The adapter never loops up to that name. -/
abbrev Lit := Nat × Bool
abbrev Triple := Lit × Lit × Lit

inductive Clause
  | empty
  | one (a : Lit)
  | two (a b : Lit)
  | three (a b c : Lit)

def valid (x : Nat → Prop) : Clause → Prop
  | .empty => False
  | .one a => holds x a
  | .two a b => holds x a ∨ holds x b
  | .three a b c => holds x a ∨ holds x b ∨ holds x c

def SAT (xs : List Clause) := ∃ x, ∀ c ∈ xs, valid x c
def yes (x : Nat → Prop) (t : Triple) := holds x t.1 ∨ holds x t.2.1 ∨ holds x t.2.2

def pos : Lit := (0,false)
def neg : Lit := (0,true)
def repeat3 (a : Lit) : Triple := (a,a,a)
def taut : Triple := (pos,neg,pos)

def triples : Clause → List Triple
  | .empty => [repeat3 pos,repeat3 neg]
  | .one a => [repeat3 a]
  | .two a b => [(a,b,b)]
  | .three a b c => [(a,b,c)]

theorem preserve (x : Nat → Prop) (c : Clause) :
    (∀ d ∈ triples c, yes x d) ↔ valid x c := by
  cases c <;> simp [triples,valid,yes,repeat3,pos,neg,holds]

def adapt (xs : List Clause) := taut :: xs.flatMap triples

theorem adapt_ok (x : Nat → Prop) (xs : List Clause) :
    (∀ d ∈ adapt xs, yes x d) ↔ ∀ c ∈ xs, valid x c := by
  have u : yes x taut := by
    unfold yes taut pos neg holds
    simp
    tauto
  constructor
  · intro all c hc
    exact (preserve x c).mp fun d hd => all d <|
      List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨c,hc,hd⟩))
  · intro all d hd
    rcases List.mem_cons.mp hd with rfl|mem
    · exact u
    obtain ⟨c,hc,out⟩ := List.mem_flatMap.mp mem
    exact (preserve x c).mpr (all c hc) d out

def countRows (xs : List Clause) := (xs.flatMap triples).length

theorem row_count (xs : List Clause) : countRows xs + 1 ≤ 2*xs.length+1 := by
  have h : countRows xs ≤ 2*xs.length := by
    unfold countRows
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have k : (triples x).length ≤ 2 := by cases x <;> simp [triples]
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  omega

def columnAt (xs : List Clause) (i : Cl (countRows xs)) : Triple :=
  (adapt xs).toArray[i.val]?.getD taut

theorem columnAt_eq (xs : List Clause) (i : Cl (countRows xs)) :
    columnAt xs i = (adapt xs).get i := by
  have h : i.val < (adapt xs).length := i.isLt
  rw [columnAt,List.getElem?_toArray,List.getElem?_eq_getElem h]
  rfl

def input (xs : List Clause) : Input (countRows xs) :=
  (fun i => (columnAt xs i).1, fun i => (columnAt xs i).2.1, fun i => (columnAt xs i).2.2)

theorem input_ok (xs : List Clause) :
    sat3 (input xs).1 (input xs).2.1 (input xs).2.2 ↔ SAT xs := by
  apply exists_congr
  intro x
  rw [←adapt_ok]
  change (∀ i, yes x (columnAt xs i)) ↔ _
  simp only [columnAt_eq]
  constructor
  · intro h d hd
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hd
    exact h i
  · exact fun h i => h _ (List.get_mem (adapt xs) i)

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
