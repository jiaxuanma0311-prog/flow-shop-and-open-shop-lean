import SearchWorkTrials
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- Generate the finite list of closures. Only the suffix lengths below
    n are requested, in descending order. -/
def task (A : Runner) (F : Formula) (a n : ℕ) (t : List Bits) (k : ℕ) : Net Port :=
  let q := F.q a n k
  let u := t[A.row q]?.getD []
  let ps := pins F a n k u
  (A.decision q).rename (wire (fun _ => .lit false) Port.lit ps)

def prepare (A : Runner) (F : Formula) (a n : ℕ) : Paid (List Plan) :=
  let s := A.slots (F.q a n 0)
  let widths := (List.range s).map A.width
  let z := cart widths
  ⟨z.out.map (task A F a n),z.visits + 1 + 2*s + z.out.length⟩

theorem prepare_out (A : Runner) (s : A.Spec) (F : Formula) (a n : ℕ) :
    (prepare A F a n).out = (A.family s F a n).plans := by
  simp only [prepare,cart_out]
  rfl

/-- A gate equation is compiled by forming k, the two conjunctions
    and their disjunction. Including a visit for reading the record. -/
def eqVisits := 1 + joinVisits 0 0 + andVisits 0 1 + negVisits 0 +
  negVisits 1 + andVisits 1 2 + orVisits 3 5

/-- Fold the equation list from the right. The accumulated tail is a
    circuit with thirteen gates per previous equation. -/
def checks : List Equation → ℕ
  | [] => 1
  | _::t => checks t + (eqVisits + andVisits 11 (13*t.length))

theorem and_block {x y g : ℕ} (a : x ≤ g) (b : y ≤ g) :
    andVisits x y ≤ block g := by
  have := Nat.mul_le_mul (show x+1 ≤ g+4 by omega) (show y+1+2 ≤ g+4 by omega)
  unfold andVisits joinVisits negVisits block
  omega

theorem checks_bound (t : List Equation) (g : ℕ) (h : 13*t.length ≤ g) :
    checks t ≤ 1 + t.length * (eqVisits + block g) := by
  induction t with
  | nil => simp [checks]
  | cons e t ih =>
    rw [List.length_cons] at h
    have a := and_block (x:=11) (y:=13*t.length) (g:=g) (by omega) (by omega)
    have b := ih (by omega)
    rw [checks,List.length_cons,Nat.succ_mul t.length]
    omega

structure Round where
  circuit : Net Port
  pick : Option Bits
  visits : ℕ

/-- First lower the circuit to equations and their direct check, then
    unroll every plan. Only the outer round must also return a witness. -/
def phase (A : Runner) (v : Net Port) (a b : ℕ) (outer : Bool) : Round :=
  let F := encode v b
  let n := b + v.size
  let test := F.check
  let ps := prepare A F a n
  let body := build test n ps.out
  let values := if outer then extract test n ps.out else ⟨none,0⟩
  ⟨body.out,values.out,
    4 + 2 * walk v + F.code.length + checks F.eqs + ps.visits + body.visits + values.visits⟩

theorem phase_circuit (A : Runner) (s : A.Spec) (v : Net Port) (a b : ℕ) (outer : Bool) :
    let F := encode v b
    let D := A.family s F a (b+v.size)
    (phase A v a b outer).circuit = combined F.check (b+v.size) D.plans := by
  simp only [phase,build_out,prepare_out A s]

theorem phase_pick (A : Runner) (s : A.Spec) (v : Net Port) (a b : ℕ) :
    let F := encode v b
    let D := A.family s F a (b+v.size)
    (phase A v a b true).pick =
      (D.plans.map (fun p => recover (query p []) [] (b+v.size))).find?
        (fun w => F.check.run (read [] w)) := by
  simp only [phase,if_true,extract_out,prepare_out A s]

/-- Each plan pays for all its prefix bits, its final check and a
    disjunction. This holds also for empty widths and empty witnesses. -/
theorem domination (test : Net Port) (n : ℕ) (ps : List Plan) :
    ps.length * (n + test.size + 3) ≤ extractionCharge test n ps := by
  have each (p : Plan) (k : ℕ) : k ≤ queryCharge p k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [queryCharge]; omega
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have := each p n
    rw [List.length_cons,Nat.succ_mul,extractionCharge]
    omega

theorem consumes {test : Net Port} {n a : ℕ} (D : Family test n a) :
    let g := (combined test n D.plans).size
    2^D.widths.sum ≤ g ∧ D.widths.sum ≤ g ∧ n ≤ g ∧ test.size ≤ g := by
  have h := domination test n D.plans
  rw [D.count,extraction_gates] at h
  have j : 2^D.widths.sum ≤ 2^D.widths.sum * (n + test.size + 3) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have k : n + test.size + 3 ≤ 2^D.widths.sum * (n + test.size + 3) := by
    simpa using Nat.mul_le_mul_right (n + test.size + 3) (Nat.one_le_two_pow (n:=D.widths.sum))
  have := Nat.lt_two_pow_self (n:=D.widths.sum)
  dsimp only
  omega

theorem plan_width (A : Runner) (F : Formula) (a n k : ℕ) (t : List Bits)
    (mem : t ∈ tuples (A.widths (F.q a n 0))) (hk : k < n) :
    let q := F.q a n k
    let u := t[A.row q]?.getD []
    q ≤ F.q a n 0 ∧ A.row q < A.slots (F.q a n 0) ∧
      (pins F a n k u).length ≤ F.q a n 0 + (A.widths (F.q a n 0)).sum := by
  intro q u
  have small : q ≤ F.q a n 0 := by unfold q Formula.q; omega
  refine ⟨small,A.fits _ _ small,?_⟩
  have z : u.length ≤ (A.widths (F.q a n 0)).sum := tuple_width mem _
  simp only [pins,List.length_append,List.length_map,List.length_range,unary_length]
  unfold Formula.q at *
  omega

theorem plan_size (p : Plan) {k n : ℕ} (h : k < n) : (p k).size ≤ queryCharge p n := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [queryCharge]
    by_cases e : k = j
    · subst k; omega
    · have := ih (by omega); omega

theorem plan_bound (test : Net Port) (n : ℕ) (ps : List Plan) {p : Plan} (hp : p ∈ ps)
    {k : ℕ} (h : k < n) : (p k).size ≤ (combined test n ps).size := by
  rw [← extraction_gates]
  have := plan_size p h
  induction ps with
  | nil => contradiction
  | cons v ps ih =>
    rw [extractionCharge]
    rcases List.mem_cons.mp hp with rfl | mem
    · omega
    · have := ih mem; omega

def scanLimit (N : ℕ) := 1 + N*((N+1)*block N + block N)
def prepLimit (N : ℕ) := (N+1)*(8*N) + 1 + 2*N + N
def phaseLimit (N : ℕ) :=
  4 + 2*(N+1) + N + (1 + N*(eqVisits + block N)) + prepLimit N + scanLimit N + scanLimit N

theorem prep_bound (A : Runner) (F : Formula) (a n N : ℕ)
    (slot : A.slots (F.q a n 0) ≤ N) (width : 2^(A.widths (F.q a n 0)).sum ≤ N) :
    (prepare A F a n).visits ≤ prepLimit N := by
  let ns := A.widths (F.q a n 0)
  have len : ns.length ≤ N := by simpa [ns,Runner.widths] using slot
  have l : (cart ns).out.length ≤ N := by rw [cart_out,tuples_length]; exact width
  have c := (cart_visits ns).trans (Nat.mul_le_mul (Nat.add_le_add_right len 1)
    (Nat.mul_le_mul_left 8 width))
  change (cart ns).visits + 1 + 2*A.slots (F.q a n 0) + (cart ns).out.length ≤ _
  unfold prepLimit
  omega

theorem phase_bound (A : Runner) (s : A.Spec) (v : Net Port) (a b N : ℕ) (outer : Bool)
    (q : (encode v b).q a (b+v.size) 0 ≤ N)
    (slots : A.slots ((encode v b).q a (b+v.size) 0) ≤ N)
    (gates : (phase A v a b outer).circuit.size ≤ N) :
    (phase A v a b outer).visits ≤ phaseLimit N := by
  let F := encode v b
  let n := b + v.size
  let D := A.family s F a n
  let ps := D.plans
  rw [phase_circuit A s] at gates
  change (combined F.check n ps).size ≤ N at gates
  obtain ⟨count,_,len,size⟩ := consumes D
  have plans : ps.length ≤ N := by rw [show ps = D.plans from rfl,D.count]; exact count.trans gates
  have nN : n ≤ N := len.trans gates
  have test : 13*F.eqs.length ≤ N := by
    rw [Nat.mul_comm,← check_size]; exact size.trans gates
  have fcode : F.code.length ≤ N := by
    change F.q a n 0 ≤ N at q
    unfold Formula.q at q
    omega
  have vN : v.size ≤ N := (Nat.le_add_left _ b).trans nN
  have prep := prep_bound A F a n N slots (count.trans gates)
  have scan := scans F.check n ps N (by rw [extraction_gates]; exact gates)
  have sN := Nat.mul_le_mul plans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (block N) (Nat.add_le_add_right nN 1)) (block N))
  have one : (build F.check n ps).visits ≤ scanLimit N :=
    scan.1.trans (Nat.add_le_add_left sN 1)
  have two : (if outer then extract F.check n ps else ⟨none,0⟩).visits ≤ scanLimit N := by
    cases outer
    · exact Nat.zero_le _
    · exact scan.2.trans (Nat.add_le_add_left sN 1)
  have chk := (checks_bound F.eqs N test).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show F.eqs.length ≤ N by omega)) 1)
  have w : walk v ≤ N+1 := by rw [walk_eq]; omega
  change 4 + 2*walk v + F.code.length + checks F.eqs + (prepare A F a n).visits +
      (build F.check n (prepare A F a n).out).visits +
      (if outer then extract F.check n (prepare A F a n).out else ⟨none,0⟩).visits ≤ _
  rw [prepare_out A s]
  unfold phaseLimit
  change 4 + 2*walk v + F.code.length + checks F.eqs + (prepare A F a n).visits +
      (build F.check n ps).visits +
      (if outer then extract F.check n ps else ⟨none,0⟩).visits ≤ _
  omega

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

