import SearchPolyFormula
import SearchPolyCode

namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

def limited (xs : List Clause) := (written xs).out.rename (Advised.limit 0)

theorem word_size (xs : List Clause) :
    (word xs).length ≤ 1000 * (vars xs + rows xs)^2 := by
  have eq : (written xs).out = raw (a xs) (b xs) (c xs) := Work.write_eq _ _ _ _
  rw [word,eq]
  have bound := cnf_quadratic (a xs) (b xs) (c xs)
  rw [Nat.add_assoc] at bound
  exact bound

variable {D : Class} (M : Machine D)
theorem word_bound : Bound M formula (fun xs => (word xs).length) :=
  ((Bound.const M formula 1000).mul (((width_bound M).add (row_bound M)).pow 2)).mono word_size

/-- The word entering both search rounds is computed directly from
zero-to-three-literal clauses, including the two empty fields. -/
theorem word_native : Can M formula (fun xs => bits (word xs)) := by
  have g : Can M formula (fun xs => flatCode (flat (limited xs))) :=
    (net M).limit (Can.nat M formula 0)
  have b : Bound M formula (fun xs => (Eliminate.encode (limited xs) (vars xs)).code.length) := by
    apply (word_bound M).mono
    intro xs
    change _ ≤ ((Eliminate.encode (limited xs) (vars xs)).input [] []
      (vars xs + (limited xs).size)).length
    simp only [Formula.input,List.length_append]
    omega
  have f := (g.encode (width_can M)).formulaCode b
  have k := ((width_can M).add g.size).unary ((width_bound M).add g.sizeBound)
  have z : Can M formula (fun _ => codeList W.bit (unary 0)) :=
    Can.const M formula (bits (unary 0))
  have code : Can M formula (fun xs =>
      codeList W.bit (Eliminate.encode (limited xs) (vars xs)).code) := f
  have tail : Can M formula (fun xs => codeList W.bit (unary (vars xs + (limited xs).size))) := k
  apply (((code.append z).append z).append tail).congr
  intro xs
  simp only [word,limited,Formula.input,List.length_nil,List.append_nil,bits]

theorem prior_native : Can M formula (fun xs => W.nat (prior xs)) :=
  prior_can M (word_native M)

#print axioms word_native
#print axioms prior_native
end SharpFlow.Advice.Eliminate.SearchPoly.CNF
