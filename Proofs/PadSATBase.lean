import PadTuples
import SearchPolyCNFWord
import SearchPolyModel
import SearchPolyArith

namespace SharpFlow.Advice.Eliminate.Wiring.Padding.SAT
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers SearchPoly Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000

/-- Use the conjunction itself and the gate-value witnesses. No circuit for
    the approximation routine, search or verifier is constructed here. -/
def F (xs : List Clause) := Eliminate.encode (CNF.limited xs) (CNF.vars xs)
def n (xs : List Clause) := CNF.vars xs + (CNF.limited xs).size
def Q (xs : List Clause) := (F xs).q 0 (n xs) 0
def request (xs : List Clause) (v : Bits) (k : ℕ) := (F xs).input [] v k

theorem correct_raw (xs : List Clause) :
    (∃ y : Bits, y.length = n xs ∧ (F xs).sat [] y = true) ↔ Uniform.SAT xs := by
  have eq : (CNF.written xs).out = raw (CNF.a xs) (CNF.b xs) (CNF.c xs) :=
    Sampling.Flexible.Work.write_eq _ _ _ _
  have h (w : Bits) : read [] w ∘ Advised.limit 0 = read [] w := Advised.limit_read [] w
  rw [F,n,encode_correct]
  simp only [CNF.limited,eq,Net.run_rename,h]
  exact (raw_ok _ _ _).trans ((compact _ _ _).trans (input_ok xs))

theorem correct {f : Bits → Bool} (spec : covers f) (xs : List Clause) :
    decideSAT f (F xs) [] (n xs) = true ↔ Uniform.SAT xs :=
  (Padding.correct spec _ _ _).trans (correct_raw xs)

theorem initial (xs : List Clause) : request xs [] (n xs) = CNF.word xs := rfl

theorem request_length (xs : List Clause) (v : Bits) (k : ℕ)
    (size : v.length + k = n xs) : (request xs v k).length = Q xs - k := by
  simp only [request,input_length,size,List.length_nil,Q,Formula.q,Nat.sub_zero]

theorem Q_eq (xs : List Clause) : Q xs = (CNF.word xs).length + n xs := by
  rw [← initial,request,input_length]
  simp only [Q,Formula.q,List.length_nil,Nat.zero_add]
  omega

theorem n_bound (xs : List Clause) : n xs ≤ 14 * (2 * xs.length + 1) := by
  have eq : (CNF.written xs).out = raw (CNF.a xs) (CNF.b xs) (CNF.c xs) :=
    Sampling.Flexible.Work.write_eq _ _ _ _
  have h := raw_size (CNF.a xs) (CNF.b xs) (CNF.c xs)
  have r := row_count xs
  rw [n,CNF.limited,Net.size_rename,eq]
  unfold CNF.vars width
  omega

theorem Q_bound (xs : List Clause) : Q xs ≤ 16014 * (2 * xs.length + 1)^2 := by
  have size := CNF.word_size xs
  have h := row_count xs
  have ub : CNF.vars xs + CNF.rows xs ≤ 4 * (2*xs.length+1) := by
    unfold CNF.vars CNF.rows width
    omega
  have a := Nat.pow_le_pow_left ub 2
  rw [Q_eq]
  nlinarith [n_bound xs,Nat.zero_le (xs.length ^ 2)]

variable {D : Class} (M : Machine D)
theorem net_can : Can M formula (fun xs => flatCode (flat (CNF.limited xs))) :=
  (CNF.net M).limit (Can.nat M formula 0)

theorem F_can : Can M formula (fun xs => fm (F xs)) :=
  (net_can M).encode (CNF.width_can M)

theorem n_can : Can M formula (fun xs => W.nat (n xs)) :=
  (CNF.width_can M).add (net_can M).size

theorem n_budget : Bound M formula n :=
  (CNF.width_bound M).add (net_can M).sizeBound

theorem code_can : Can M formula (fun xs => bits (F xs).code) := by
  apply (F_can M).formulaCode
  apply (CNF.word_bound M).mono
  intro xs
  rw [← initial]
  simp only [request,Formula.input,List.length_append]
  omega

theorem Q_can : Can M formula (fun xs => W.nat (Q xs)) := by
  simp only [Q_eq]
  exact (CNF.word_native M).len.add (n_can M)

theorem Q_budget : Bound M formula Q := by
  apply ((CNF.word_bound M).add (n_budget M)).mono
  intro xs
  exact (Q_eq xs).le

#print axioms correct
#print axioms Q_bound
#print axioms F_can
#print axioms code_can

end SharpFlow.Advice.Eliminate.Wiring.Padding.SAT

