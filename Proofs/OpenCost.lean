import OpenTheorem

/-! Count list visits and port tests in a dense, executable reduction.
This is a unit-cost model for operations on records, with the clauses
accessible by index. A scan of a list is charged once per inspected entry. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Work
open Padding

abbrev Timed (A : Type) := A × Nat
abbrev Records := List (Edge × Nat)
abbrev Dense := List (List Nat)

variable {A B : Type}

def scanFirst (p : A → Bool) : List A → Timed (Option A)
  | [] => (none,0)
  | x :: xs => if p x then (some x,1) else
    let r := scanFirst p xs
    (r.1,r.2+1)

theorem scan_spec (p : A → Bool) (xs : List A) :
    (scanFirst p xs).1 = xs.find? p ∧ (scanFirst p xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scanFirst]
  | cons x xs ih =>
    cases h : p x <;> simp [scanFirst,List.find?_cons,h,ih.1,ih.2]

def unique [DecidableEq A] : List A → Timed (List A)
  | [] => ([],0)
  | x :: xs =>
    let f := scanFirst (fun y => decide (x = y)) xs
    let r := unique xs
    (if f.1 = none then x :: r.1 else r.1,r.2+f.2+1)

theorem unique_spec [DecidableEq A] (xs : List A) :
    (unique xs).1 = distinctList xs ∧ (unique xs).2 ≤ xs.length*xs.length := by
  induction xs with
  | nil => simp [unique,distinctList]
  | cons x xs ih =>
    have a := scan_spec (fun y => decide (x = y)) xs
    have n : (scanFirst (fun y => decide (x = y)) xs).1 = none ↔ x ∉ xs := by
      rw [a.1,List.find?_eq_none]
      simp only [decide_eq_true_eq]
      exact ⟨fun r h => r x h rfl,fun h y hy e => h (e.symm ▸ hy)⟩
    constructor
    · simp only [unique,distinctList,ih.1,n]
      split <;> simp_all
    · simp only [unique,List.length_cons,Nat.succ_mul,Nat.mul_succ]
      omega

def walk (f : A → Timed B) : List A → Timed (List B)
  | [] => ([],0)
  | x :: xs =>
    let a := f x
    let b := walk f xs
    (a.1::b.1,a.2+b.2+1)

theorem walk_values (f : A → Timed B) (xs : List A) :
    (walk f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs <;> simp_all [walk]

theorem walk_cost (f : A → Timed B) (xs : List A) {b}
    (h : ∀ x, (f x).2 ≤ b) : (walk f xs).2 ≤ xs.length*(b+1) := by
  induction xs with
  | nil => simp [walk]
  | cons x xs ih =>
    have a := h x
    simp only [walk,List.length_cons,Nat.succ_mul]
    omega

def findWeight (rs : Records) (e : Edge) : Timed Nat :=
  let a := scanFirst (fun t => decide (t.1 = e)) rs
  ((a.1.map Prod.snd).getD 0,a.2)

def hits (rs : Records) (z : Vertex) :=
  (rs.map Prod.fst).filter
    (fun e => decide ((z.1 = false ∧ z.2 = e.1) ∨ (z.1 = true ∧ z.2 = e.2)))

def load (rs : Records) (z : Vertex) : Timed Nat :=
  let x := unique (hits rs z)
  let r := walk (findWeight rs) x.1
  (if x.1 = [] then 6 else r.1.sum,2*rs.length + x.2 + r.2 + x.1.length + 1)

def loadBudget (r : Nat) := 2*r + r*r + r*(r+1) + r + 1

theorem load_cost (rs : Records) (z : Vertex) {r} (h : rs.length ≤ r) :
    (load rs z).2 ≤ loadBudget r := by
  have hl : (hits rs z).length ≤ r :=
    Nat.le_trans (List.length_filter_le _ _) (by simpa using h)
  obtain ⟨u,v⟩ := unique_spec (hits rs z)
  have b := Nat.le_trans v (Nat.mul_le_mul hl hl)
  have len : (unique (hits rs z)).1.length ≤ r := by
    rw [u]
    exact Nat.le_trans (distinct_spec _).2.1 hl
  have cost := walk_cost (findWeight rs) (unique (hits rs z)).1 (b:=r)
    (fun e => Nat.le_trans (scan_spec (fun t : Edge × Nat => decide (t.1 = e)) rs).2 h)
  have a := Nat.le_trans cost (Nat.mul_le_mul_right (r+1) len)
  simp only [load,loadBudget]
  omega

def cell (rs : Records) (x y : Index) : Timed Nat :=
  let a := decodeCell x y
  if coord false a = x ∧ coord true a = y then
    match a with
    | .old _ _ e => findWeight rs e
    | .add v _ t =>
      let d := load rs v
      (if t < 6 - d.1 then 1 else 0,d.2)
  else (0,0)

theorem cell_cost (rs : Records) (x y : Index) {r} (h : rs.length ≤ r) :
    (cell rs x y).2 ≤ loadBudget r := by
  unfold cell
  cases decodeCell x y with
  | old b u e =>
    have w : (findWeight rs e).2 ≤ r :=
      Nat.le_trans (scan_spec (fun t : Edge × Nat => decide (t.1 = e)) rs).2 h
    dsimp only
    split
    · exact Nat.le_trans w (by unfold loadBudget; omega)
    · exact Nat.zero_le _
  | add v j t =>
    dsimp only
    split
    · exact load_cost rs v h
    · exact Nat.zero_le _


theorem same_unique (es : List Edge) : distinctList es = uniqueEdges es := by
  induction es with
  | nil => rfl
  | cons x xs ih => simp only [distinctList,uniqueEdges,ih]

variable {m n : Nat} (i j k : Cl n → Var m)

theorem lookup_value (e : Edge) : (findWeight (arrows i j k) e).1 = lookup i j k e := by
  simp only [findWeight,lookup,(scan_spec _ _).1]
  cases (arrows i j k).find? (fun t => decide (t.1 = e)) <;> rfl

theorem load_value (z : Vertex) : (load (arrows i j k) z).1 = getLoad i j k z := by
  simp only [load,walk_values,lookup_value,(unique_spec _).1,same_unique]
  rfl

theorem cell_value (x y : Index) :
    (cell (arrows i j k) x y).1 = makeSquare i j k x y := by
  unfold cell makeSquare table
  cases decodeCell x y <;> dsimp only <;> split <;> simp [cost,lookup_value,load_value]

def raw (m n : Nat) :=
  (nodes m n).flatMap (fun x =>
    (allFin 3).map (fun p => ((side x,number x),p) : Fin 3 → Index))

theorem raw_size (m n) : (raw m n).length = 3*nodeBound m n := by
  rw [raw,flat_length (d:=3) _ _ (by intro; simp),nodes_length,Nat.mul_comm]

def materialize (xs : List Index) (a : Index → Index → Nat) : Dense :=
  xs.map (fun x => xs.map (a x))

def writeRows (rs : Records) (xs : List Index) : Timed Dense :=
  walk (fun x => walk (cell rs x) xs) xs

theorem write_cost (rs : Records) (xs : List Index) {d r}
    (a : xs.length ≤ d) (b : rs.length ≤ r) :
    (writeRows rs xs).2 ≤ d * (d * (loadBudget r + 1) + 1) := by
  have lim : ∀ x, (walk (cell rs x) xs).2 ≤ d * (loadBudget r + 1) := by
    intro x
    exact Nat.le_trans (walk_cost _ _ (fun y => cell_cost rs x y b))
      (Nat.mul_le_mul_right _ a)
  exact Nat.le_trans (walk_cost _ xs lim) (Nat.mul_le_mul_right _ a)

def ports :=
  walk (fun x => (outgoing i j k x, (pattern i j k (frame i j k x)).length)) (nodes m n)

theorem ports_spec :
    (ports i j k).1.flatten = arrows i j k ∧ (ports i j k).2 ≤ nodeBound m n * 5 := by
  constructor
  · rw [ports,walk_values,arrows,List.flatMap_def]
  · rw [← nodes_length]
    exact walk_cost _ _ (b:=4) (fun _ => (frame_bounds i j k _).1)

/- Both raw lists are generated once. Account for two enumerations of
   nodes, three copy indices per node and flattening the accepted edges. -/
def reductionRun : Timed Dense :=
  let a := ports i j k
  let b := unique (raw m n)
  let c := writeRows a.1.flatten b.1
  (c.1, 5*nodeBound m n + a.2 + a.1.flatten.length + b.2 + c.2)

def preparation (N : Nat) :=
  14*N + (3*N)*(3*N) + 3*N * (3*N * (loadBudget (4*N) + 1) + 1)

theorem run_spec :
    (reductionRun i j k).1 = materialize (indices m n) (makeSquare i j k) ∧
    (reductionRun i j k).2 ≤ preparation (nodeBound m n) := by
  obtain ⟨p,q⟩ := ports_spec i j k
  obtain ⟨u,v⟩ := unique_spec (raw m n)
  rw [raw_size] at v
  change (unique (raw m n)).1 = indices m n at u
  simp only [reductionRun,p,u]
  constructor
  · simp only [writeRows,walk_values,cell_value,materialize]
  · have a := arrows_size i j k
    have b := write_cost _ _ (indices_size m n).2 a
    unfold preparation
    omega


/- The solver receives exactly the array of processing times. Its
   returned pair consists of a feasible makespan and a work count. -/
def Approx (solve : Dense → Timed Nat) (a b : Nat) : Prop :=
  ∀ xs A, Balanced xs A →
    let u := solve (materialize xs A)
    (∃ s, Scheduled A u.1 s) ∧ ∀ t, Best A t → b*u.1 ≤ a*t

def SolverBound (solve : Dense → Timed Nat) (c d : Nat) : Prop :=
  ∀ xs A, Balanced xs A →
    (solve (materialize xs A)).2 ≤ c * (xs.length + 1)^d

def decision (solve : Dense → Timed Nat) : Timed Bool :=
  let input := reductionRun i j k
  let answer := solve input.1
  (decide (answer.1 < 8),input.2 + answer.2 + 1)

def decisionBudget (N c d : Nat) :=
  preparation N + c * (3*N + 1)^d + 1

theorem solve_nae {solve : Dense → Timed Nat} {a b c d : Nat}
    (ok : Approx solve a b) (strict : 3*a < 4*b)
    (fast : SolverBound solve c d) :
    ((decision i j k solve).1 = true ↔ Sat i j k) ∧
    (decision i j k solve).2 ≤ decisionBudget (nodeBound m n) c d := by
  obtain ⟨eq,budget⟩ := run_spec i j k
  constructor
  · simp only [decision,eq,decide_eq_true_eq]
    obtain ⟨⟨s,h⟩,ratio⟩ := ok _ _ (balanced i j k)
    exact approximation_test i j k h ratio strict
  · have size := Nat.add_le_add_right (indices_size m n).2 1
    have call := Nat.le_trans (fast _ _ (balanced i j k))
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left size d))
    rw [← eq] at call
    exact Nat.add_le_add_right (Nat.add_le_add budget call) 1

theorem node_size {m n s : Nat} (hm : m ≤ s) (hn : n+1 ≤ s) :
    nodeBound m n ≤ 274 * (s*s) := by
  have a : (29 * total n + 1)*3 ≤ s*264 := by unfold total; omega
  have b := Nat.mul_le_mul hm a
  rw [← Nat.mul_assoc s s 264] at b
  have c : s ≤ s*s := by
    have h := Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    simpa using h
  unfold nodeBound
  omega

theorem preparation_mono {N M : Nat} (h : N ≤ M) : preparation N ≤ preparation M := by
  have d := Nat.mul_le_mul_left 3 h
  have r := Nat.mul_le_mul_left 4 h
  have l : loadBudget (4*N) ≤ loadBudget (4*M) := by
    have a := Nat.mul_le_mul r r
    have b := Nat.mul_le_mul r (Nat.add_le_add_right r 1)
    unfold loadBudget
    omega
  have a := Nat.mul_le_mul d d
  have b := Nat.mul_le_mul d (Nat.add_le_add_right l 1)
  have c := Nat.mul_le_mul d (Nat.add_le_add_right b 1)
  unfold preparation
  omega

theorem decision_polynomial {solve : Dense → Timed Nat} {a b c d : Nat}
    (ok : Approx solve a b) (strict : 3*a < 4*b)
    (fast : SolverBound solve c d) :
    let s := m + (n+1)
    ((decision i j k solve).1 = true ↔ Sat i j k) ∧
    (decision i j k solve).2 ≤ decisionBudget (274 * (s*s)) c d := by
  obtain ⟨x,y⟩ := solve_nae i j k ok strict fast
  have h := node_size (Nat.le_add_right m (n+1)) (Nat.le_add_left (n+1) m)
  have call := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1) d)
  exact ⟨x,Nat.le_trans y (Nat.add_le_add_right (Nat.add_le_add (preparation_mono h) call) 1)⟩

end FlowShop.OpenShop.Global.Assembly.Construction.Work
