import SearchPolyCNFIndex
import SearchPolyNet

namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

variable {D : Class} (M : Machine D)

theorem makeLiteral (col : ∀ xs : List Clause, Cl (countRows xs) → Literal (vars xs))
    (h : Can M formula (fun xs => cm (col xs))) :
    Can M ctx (fun i => flatCode (flat (literal (col i.x (keyAt i))))) := by
  let j := fun i : Step rows => col i.x (keyAt i)
  have cell := lookup M col h
  have wire : Can M ctx (fun i => port (.bit (j i).1.val)) :=
    (Can.const M ctx (.nat 2)).pair cell.left
  have z := wire.ret
  apply (cell.right.branch z.notNet z).congr
  intro i
  change (if (j i).2 then _ else _) = flatCode (flat (literal (j i)))
  simp only [literal]
  split <;> rfl

/-- Induction step for the exact right-to-left traversal. The code
rebuilds the NAND list and updates its visit count at every iteration. -/
theorem step : Can M ctx (fun i => state i.x (i.k+1)) := by
  have old : Can M ctx (fun i => W.pair
      (flatCode (flat (partialWrite i.x i.k).out)) (.nat (partialWrite i.x i.k).visits)) :=
    Can.prev M formula rows state
  have x := makeLiteral M a (packed M).left
  have y := makeLiteral M b (packed M).right.left
  have z := makeLiteral M c (packed M).right.right
  have term := x.disj (y.disj z)
  have full := term.conj old.left
  have X := Can.size x
  have Y := Can.size y
  have Z := Can.size z
  have k (n : ℕ) := Can.const M ctx (.nat n)
  have clauseCost := (((k (3 + 3*Work.negVisits 0)).add (or_fee Y Z)).add
    (or_fee X ((Y.add Z).add (k 3))))
  have both := and_fee (Can.size term) (Can.size old.left)
  have visits := old.right.add ((clauseCost.add both).add (k 1))
  apply (full.pair visits).congr
  intro i
  rw [state,next i.x i.k i.lt]
  rfl

theorem compute : Can M formula (fun xs =>
    W.pair (flatCode (flat (written xs).out)) (.nat (written xs).visits)) := by
  have init : Can M formula (fun xs => state xs 0) := by
    apply (Can.const M formula (.pair (flatCode (flat (.ret (.lit true)))) (.nat 1))).congr
    intro xs
    rw [state,zero]
  apply (Can.loop state (row_can M) (row_bound M) (cap_bound M)
    (fun xs i _ => state_size xs i) init (step M)).congr
  intro xs
  rw [state,final]

theorem net : Can M formula (fun xs => flatCode (flat (written xs).out)) :=
  (compute M).left

theorem visits : Can M formula (fun xs => W.nat (written xs).visits) :=
  (compute M).right

def word (xs : List Clause) :=
  let v := (written xs).out.rename (Advised.limit 0)
  (encode v (vars xs)).input [] [] (vars xs + v.size)

def prior (xs : List Clause) :=
  let w := word xs
  vars xs + countRows xs + 4 + (written xs).visits +
      3*Work.walk (written xs).out + 3*w.length

theorem prior_can (h : Can M formula (fun xs => bits (word xs))) :
    Can M formula (fun xs => W.nat (prior xs)) := by
  have k (n : ℕ) := Can.const M formula (.nat n)
  have n : Can M formula (fun xs => W.nat (countRows xs)) := by
    apply ((row_can M).sub (k 1)).congr
    intro xs
    rw [rows,Nat.add_sub_cancel]
  have walk : Can M formula (fun xs => W.nat (Work.walk (written xs).out)) := by
    apply ((Can.size (net M)).add (k 1)).congr
    intro xs
    rw [Work.walk_eq]
  have len : Can M formula (fun xs => W.nat (word xs).length) := by
    apply (h.comp (M.len M.identity)).congr
    simp [bits]
  exact (((((width_can M).add n).add (k 4)).add (visits M)).add ((k 3).mul walk)).add
    ((k 3).mul len)

#print axioms compute
#print axioms preparation

end SharpFlow.Advice.Eliminate.SearchPoly.CNF
