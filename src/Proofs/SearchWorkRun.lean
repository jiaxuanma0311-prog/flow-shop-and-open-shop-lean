import SearchWorkPhase
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

/-- Reserve the unary query and gate counters and traverse the
    materialized gate list. Widths, pins and the tuple are shared. -/
def runPhase (A : Runner) (v : Net Port) (a b : ℕ) (outer : Bool) : Round :=
  let d := phase A v a b outer
  let q := (encode v b).q a (b+v.size) 0
  ⟨d.circuit,d.pick,d.visits + q + walk d.circuit + 1⟩

/-- First circuit negated and rewired onto the table input. -/
def accept (A : Runner) (i : ℕ) : Paid (Net Port) :=
  let a := A.width i
  let b := A.cert i
  let rawNet := A.verifier i
  let v := rawNet.rename (Advised.limit a)
  let d := runPhase A v a b false
  ⟨d.circuit.neg.rename Test.switch,3 + i + a + b + walk rawNet + d.visits +
    negVisits d.circuit.size + walk d.circuit.neg⟩

def sample (A : Runner) (i : ℕ) : Paid Bits :=
  let a := A.width i
  let d := accept A i
  let e := runPhase A d.out 0 a true
  ⟨(e.pick.getD []).take a,d.visits + e.visits + a + 2⟩

theorem inner_eq (A : Runner) (s : A.Spec) (i : ℕ) :
    (runPhase A (A.table i).V (A.width i) (A.cert i) false).circuit =
      (A.table i).inside (A.firstFamily s i) := phase_circuit A s (A.table i).V (A.width i) (A.cert i) false

theorem accept_eq (A : Runner) (s : A.Spec) (i : ℕ) :
    (accept A i).out = (A.table i).accept (A.firstFamily s i) := by
  change (runPhase A (A.table i).V (A.width i) (A.cert i) false).circuit.neg.rename _ = _
  rw [inner_eq A s]
  rfl

theorem sample_eq (A : Runner) (s : A.Spec) (i : ℕ) :
    (sample A i).out = A.findTable s i := by
  simp only [sample,runPhase,accept_eq A s,phase_pick A s]
  rfl

theorem sample_ok (A : Runner) (s : A.Spec) (i : ℕ) :
    A.valid i (sample A i).out := by rw [sample_eq A s]; exact A.findTable_valid s i

variable {m n : ℕ}

/-- Costs of the three literal circuits and two disjunctions. Count
    reading each literal even when no negation is needed. -/
def clauseVisits (a b c : Literal m) :=
  let x := (literal a).size
  let y := (literal b).size
  let z := (literal c).size
  3 + 3*negVisits 0 + orVisits y z + orVisits x (y+z+3)

def writeClauses (a b c : Cl n → Literal m) : List (Cl n) → Paid (Net Port)
  | [] => ⟨.ret (.lit true),1⟩
  | j::js =>
    let t := writeClauses a b c js
    let x := clause (a j) (b j) (c j)
    ⟨x.conj t.out,t.visits + (clauseVisits (a j) (b j) (c j) +
      andVisits x.size t.out.size + 1)⟩

theorem write_eq (a b c : Cl n → Literal m) (js : List (Cl n)) :
    (writeClauses a b c js).out = andAll (fun j => clause (a j) (b j) (c j)) js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [writeClauses,andAll,ih]

theorem write_bound (a b c : Cl n → Literal m) (js : List (Cl n)) :
    let w := writeClauses a b c js
    w.out.size ≤ 11 * js.length ∧
    w.visits ≤ 1 + js.length * (16 + 3 * block (11*js.length)) := by
  induction js with
  | nil => simp [writeClauses,Net.size]
  | cons j js ih =>
    dsimp only at ih
    let N := 11*(js.length+1)
    have va := literal_size (a j)
    have vb := literal_size (b j)
    have vc := literal_size (c j)
    have cc : (clause (a j) (b j) (c j)).size ≤ 9 := by
      rw [clause,Net.size_disj,Net.size_disj]
      omega
    have nN : 11 ≤ N := by unfold N; omega
    have c1 := or_block (x:=(literal (b j)).size) (y:=(literal (c j)).size) (g:=N)
      (by omega) (by omega)
    have c2 := or_block (x:=(literal (a j)).size)
      (y:=(literal (b j)).size+(literal (c j)).size+3) (g:=N) (by omega) (by omega)
    have c3 := and_block (x:=(clause (a j) (b j) (c j)).size)
      (y:=(writeClauses a b c js).out.size) (g:=N) (by omega) (by unfold N; omega)
    have small : 11*js.length ≤ N := by unfold N; omega
    have bb : block (11*js.length) ≤ block N := by unfold block; gcongr
    have prev := ih.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left js.length
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 bb) 16)) 1)
    simp only [writeClauses,Net.size_conj,List.length_cons,clauseVisits,negVisits]
    rw [Nat.succ_mul js.length]
    unfold N at *
    constructor <;> omega

/-- No proofs of existence, SAT or good tables are parameters of this
    executable routine. The six fields of A are the only generators. -/
def decide (A : Runner) (a b c : Cl n → Literal m) : Paid Bool :=
  let w := writeClauses a b c (List.finRange (n+1))
  let v := w.out.rename (Advised.limit 0)
  let F := encode v m
  let input := F.input [] [] (m+v.size)
  let q := input.length
  let i := A.row q
  let t := sample A i
  let d := A.decision q
  ⟨d.run (read [] (input ++ t.out)),
    m + n + 4 + w.visits + 3*walk w.out + 3*q + t.visits + t.out.length + walk d⟩

theorem decide_eq (A : Runner) (s : A.Spec) (a b c : Cl n → Literal m) :
    (decide A a b c).out = Flexible.decideCNF A s a b c := by
  simp only [decide,write_eq,sample_eq A s]
  rfl

theorem decide_iff (A : Runner) (s : A.Spec) (a b c : Cl n → Literal m) :
    (decide A a b c).out = true ↔ Satisfiable a b c := by
  rw [decide_eq A s,Flexible.decideCNF_iff]


end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

