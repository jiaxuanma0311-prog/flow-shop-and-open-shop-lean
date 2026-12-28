import CurrentCostOpenNative
import JointInvoice

namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

/-- All three columns are evaluated from the same list of binary names. -/
def namesFor (xs : List Clause) :=
  let u := Uniform.input xs
  pool u.1 u.2.1 u.2.2

def a (xs : List Clause) := column (namesFor xs) (Uniform.input xs).1
def b (xs : List Clause) := column (namesFor xs) (Uniform.input xs).2.1
def c (xs : List Clause) := column (namesFor xs) (Uniform.input xs).2.2

def rows (xs : List Clause) := countRows xs + 1
def vars (xs : List Clause) := width (countRows xs)
def written (xs : List Clause) :=
  Work.writeClauses (a xs) (b xs) (c xs) (List.finRange (rows xs))

def columnsP :=
  let u := numberP poolP P.arg.l
  let v := numberP poolP P.arg.r.l
  let z := numberP poolP P.arg.r.r
  u.pair (v.pair z)

def packP : Registers.Algorithm := ⟨repeated,sourceArray.bind columnsP⟩

theorem columns_at {n : ℕ} (u v z : Column n) :
    columnsP.go n (codeInput (u,v,z)) =
      W.pair (cm (column (pool u v z) u))
        (W.pair (cm (column (pool u v z) v)) (cm (column (pool u v z) z))) := by
  let inp := codeInput (u,v,z)
  have l : P.arg.l.go n inp = rawC u := rfl
  have m : P.arg.r.l.go n inp = rawC v := rfl
  have r : P.arg.r.r.go n inp = rawC z := rfl
  have hp : poolP.go n inp = codeList W.nat (pool u v z) :=
    cat_at (cat_at (names_at l) (names_at m)) (names_at r)
  exact congrArg₂ W.pair (number_at hp l)
    (congrArg₂ W.pair (number_at hp m) (number_at hp r))

theorem pack_at (xs : List Clause) :
    packP.eval (formula xs) = .pair (cm (a xs)) (.pair (cm (b xs)) (cm (c xs))) := by
  rw [packP, Registers.Algorithm.eval]
  change (sourceArray.bind columnsP).go (repeated.go 0 (formula xs)).list.length
    (formula xs) = _
  rw [rows_header,P.go,sourceArray_at]
  exact columns_at _ _ _

theorem columns_computable {D : Class} (M : Native D) :
    M.poly packP.eval := M.simulate packP

def partialWrite (xs : List Clause) (i : ℕ) :=
  Work.writeClauses (a xs) (b xs) (c xs) ((List.finRange (rows xs)).drop (rows xs - i))

theorem zero (xs : List Clause) :
    partialWrite xs 0 = ⟨Net.ret (.lit true),1⟩ := by
  rw [partialWrite,Nat.sub_zero,List.drop_eq_nil_of_le (by simp)]
  rfl

theorem final (xs : List Clause) : partialWrite xs (rows xs) = written xs := by
  rw [partialWrite,Nat.sub_self,List.drop_zero]
  rfl

def offset (xs : List Clause) (i : ℕ) (h : i < rows xs) : Cl (countRows xs) :=
  ⟨rows xs - (i+1), by unfold rows at *; omega⟩

theorem next (xs : List Clause) (i : ℕ) (h : i < rows xs) :
    let j := offset xs i h
    let t := partialWrite xs i
    let x := Eliminate.clause (a xs j) (b xs j) (c xs j)
    partialWrite xs (i+1) =
      ⟨x.conj t.out,t.visits + (Work.clauseVisits (a xs j) (b xs j) (c xs j) +
        Work.andVisits x.size t.out.size + 1)⟩ := by
  have eq : (List.finRange (rows xs)).drop (rows xs - (i+1)) =
      offset xs i h :: (List.finRange (rows xs)).drop (rows xs - i) := by
    rw [List.drop_eq_getElem_cons (by simp; omega),List.getElem_finRange,
      show rows xs - (i+1) + 1 = rows xs - i by omega]
    rfl
  simp only [partialWrite,eq,Work.writeClauses]

theorem initial_output (gen : Wiring.Invoice.Generator) (xs : List Clause) :
    let v := (written xs).out.rename (Advised.limit 0)
    let w := (encode v (vars xs)).input [] [] (vars xs + v.size)
    let init := vars xs + countRows xs + 4 + (written xs).visits +
      3*Work.walk (written xs).out + 3*w.length
    (Wiring.Invoice.run gen xs).1 =
      (Work.Link.finish (Wiring.Invoice.feed gen) w init).1.out := rfl

end SharpFlow.Advice.Eliminate.SearchPoly.CNF
