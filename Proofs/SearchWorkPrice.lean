import SearchWorkRun
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)

/-- Time supplied for the six generator calls (including writing their
    outputs). A single envelope for their sum at each argument suffices. -/
structure Rates where
  row : ℕ → ℕ
  slots : ℕ → ℕ
  width : ℕ → ℕ
  cert : ℕ → ℕ
  verifier : ℕ → ℕ
  decision : ℕ → ℕ

def Rates.all (r : Rates) (x : ℕ) :=
  r.row x + r.slots x + r.width x + r.cert x + r.verifier x + r.decision x

def Rates.Poly (r : Rates) (e : ℕ) := ∀ x, r.all x ≤ (x+2)^e

/-- Every visit reserves all generator calls up to the maximum argument.
    This deliberately overpays repeated calls and requires no memoization.
    The reservation is an accounting device, not a computation of r. -/
def reserve (r : Rates) (z : ℕ) :=
  ((List.range (z+1)).map r.all).sum

theorem source_charge (r : Rates) {z j : ℕ} (h : j ≤ z) :
    r.all j ≤ reserve r z := by
  apply List.le_sum_of_mem
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩

theorem reserve_bound {r : Rates} {e : ℕ} (h : r.Poly e) (z : ℕ) :
    reserve r z ≤ (z+1)*(z+2)^e := by
  let xs := (List.range (z+1)).map r.all
  have t : ∀ y ∈ xs, y ≤ (z+2)^e := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hj
    exact (h j).trans (Nat.pow_le_pow_left (by omega) _)
  simpa only [xs,List.length_map,List.length_range,smul_eq_mul] using
    List.sum_le_card_nsmul xs _ t

/-- A unary index lookup reads at most the available prefix, including
    when an input names an out-of-range port. -/
def lookup {α : Type} : List α → ℕ → Paid (Option α)
  | [], _ => ⟨none,1⟩
  | x::_, 0 => ⟨some x,1⟩
  | _::xs, j+1 =>
    let d := lookup xs j
    ⟨d.out,d.visits+1⟩

theorem lookup_cost {α : Type} (xs : List α) (j : ℕ) :
    (lookup xs j).out = xs[j]? ∧ (lookup xs j).visits ≤ xs.length+1 := by
  induction xs generalizing j with
  | nil => simp [lookup]
  | cons x xs ih =>
    cases j with
    | zero => simp [lookup]
    | succ j =>
      simp only [lookup,List.getElem?_cons_succ,List.length_cons]
      exact ⟨(ih j).1,Nat.add_le_add_right (ih j).2 1⟩

/-- Radius of one execution. The padding scans in runPhase include q
    and the returned circuit. The slots are paid for by prepare. -/
theorem local_radius (A : Runner) (v : Net Port) (a b : ℕ) (outer : Bool) :
    let F := encode v b
    let q := F.q a (b+v.size) 0
    let d := runPhase A v a b outer
    q ≤ d.visits ∧ A.slots q ≤ d.visits ∧ d.circuit.size ≤ d.visits := by
  intro F q d
  have sl : A.slots q ≤ (prepare A F a (b+v.size)).visits := by
    simp only [prepare]
    unfold q
    omega
  have sp : A.slots q ≤ (phase A v a b outer).visits := by
    simp only [phase]
    unfold F at sl
    omega
  dsimp only [d,runPhase]
  rw [walk_eq]
  unfold q F at *
  omega

theorem tasks_in_range (A : Runner) (s : A.Spec) (v : Net Port) (a b : ℕ) (outer : Bool)
    (k : ℕ) (hk : k < b+v.size) (t : List Bits)
    (mem : t ∈ tuples (A.widths ((encode v b).q a (b+v.size) 0))) :
    let F := encode v b
    let n := b+v.size
    let z := (runPhase A v a b outer).visits
    let j := F.q a n k
    let selected := t[A.row j]?.getD []
    j ≤ z ∧ A.row j ≤ z ∧ t.length ≤ z ∧ (pins F a n k selected).length ≤ 2*z ∧
    (A.decision j).size ≤ z ∧ n ≤ z ∧ F.check.size ≤ z := by
  intro F n z j selected
  let D := A.family s F a n
  obtain ⟨q,sl,lg⟩ := local_radius A v a b outer
  have gate : (combined F.check n D.plans).size ≤ z := by
    rw [show combined F.check n D.plans = (phase A v a b outer).circuit from
      (phase_circuit A s v a b outer).symm]
    exact lg
  have p : A.ask F a n t ∈ D.plans := List.mem_map.mpr ⟨t,mem,rfl⟩
  have y := (plan_bound _ _ _ p hk).trans gate
  rw [Runner.ask_size] at y
  obtain ⟨_,wt,nn,cc⟩ := consumes D
  have w : (A.widths (F.q a n 0)).sum ≤ z := wt.trans gate
  have len : t.length = A.slots (F.q a n 0) := by
    simpa only [Runner.widths,List.length_map,List.length_range] using
      congrArg List.length (tuple_shape mem)
  obtain ⟨small,inRange,pin⟩ := plan_width A F a n k t mem hk
  refine ⟨small.trans q,inRange.le.trans sl,len.le.trans sl,pin.trans ?_,y,
    nn.trans gate,cc.trans gate⟩
  rw [two_mul]
  exact Nat.add_le_add q w

/-- Fixed tariff in elementary cell operations. Values are persistent
    lists and unary counters. A round visit can copy or scan the input,
    a mapped prefix or a block of pins. A circuit visit may descend all
    outstanding Option tags, then scan a full list. A copy of a cell
    containing a name or counter is charged a scan too. The three factors
    pay for list cells, nested name operations and unary comparisons.
    The constant allows 256 such passes/branches per visit. -/
def cellCost (z : ℕ) := 256*(2*z+16)^3
def invoice (r : Rates) (z : ℕ) := z*(cellCost z + reserve r z)
def timeLimit (e z : ℕ) := z*(cellCost z + (z+1)*(z+2)^e)

theorem invoice_bound {r : Rates} {e z Z : ℕ} (h : r.Poly e) (u : z ≤ Z) :
    invoice r z ≤ timeLimit e Z := by
  unfold invoice timeLimit
  apply Nat.mul_le_mul u
  apply Nat.add_le_add
  · unfold cellCost
    gcongr
  · apply (reserve_bound h z).trans
    gcongr

theorem phase_calls (A : Runner) (v : Net Port) (a b : ℕ) (outer : Bool)
    {Z : ℕ} (u : (runPhase A v a b outer).visits ≤ Z) (r : Rates) :
    let F := encode v b
    let n := b+v.size
    let q := F.q a n 0
    r.slots q ≤ reserve r Z ∧
      (∀ i < A.slots q, r.width i ≤ reserve r Z) ∧
      ∀ k, r.row (F.q a n k) + r.decision (F.q a n k) ≤ reserve r Z := by
  intro F n q
  obtain ⟨q₁,sl,_⟩ := local_radius A v a b outer
  have q₂ : q ≤ Z := q₁.trans u
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (source_charge r q₂)
    unfold Rates.all
    omega
  · intro i hi
    apply le_trans _ (source_charge r (hi.le.trans (sl.trans u)))
    unfold Rates.all
    omega
  · intro k
    have short : F.q a n k ≤ q := by unfold q Formula.q; omega
    apply le_trans _ (source_charge r (short.trans q₂))
    unfold Rates.all
    omega

theorem sample_radius (A : Runner) (i : ℕ) :
    let T := A.table i
    let z := (sample A i).visits
    i ≤ z ∧ T.a ≤ z ∧ T.b ≤ z ∧
    (runPhase A T.V T.a T.b false).visits ≤ z ∧
    (runPhase A (accept A i).out 0 T.a true).visits ≤ z := by
  simp only [Runner.table,sample,accept]
  omega

theorem decision_radius {m n : ℕ} (A : Runner) (a b c : Cl n → Literal m) :
    let q := cnfLength a b c
    let t := sample A (A.row q)
    let z := (decide A a b c).visits
    q ≤ z ∧ m+n ≤ z ∧ t.visits ≤ z ∧ t.out.length ≤ z ∧ (A.decision q).size ≤ z := by
  simp only [decide,write_eq,cnfLength,cnf,cnfNet,raw,walk_eq]
  omega


end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

