import RoutePivot

namespace SharpFlow.Elimination

/-- A list of coordinates with a direct array address for each. An
    equality proof is only needed when proving correctness. -/
structure Layout (A : Type) where
  coords : List A
  addr : A → ℕ

namespace Layout
variable {A K : Type} [Field K] [DecidableEq K] (l : Layout A)

def Correct := ∀ i : A, l.coords[l.addr i]? = some i

/-- Store every coordinate before the next pivot is processed. Without
    this conversion, composing functions can reevaluate old pivots. -/
@[noinline] def cache (x : A → K) : A → K :=
  let values := (l.coords.map x).toArray
  fun i => values[l.addr i]?.getD 0

omit [DecidableEq K] in
theorem cache_eq (ok : l.Correct) (x : A → K) : l.cache x = x := by
  funext i
  simp [cache, List.getElem?_map,ok i]

/-- Scalar field operations; array indices are direct addresses.
    A pivot uses one division before the dense pass. -/
def evaluate (x : A → K) : List (Pivot A K) → (A → K) × ℕ
  | [] => (x,0)
  | p::ps =>
    let y := evaluate x ps
    let r := y.1 p.1 / p.2 p.1
    (l.cache fun j => y.1 j - r * p.2 j,y.2 + (2*l.coords.length+1))

omit [DecidableEq K] in
theorem evaluate_spec (ok : l.Correct) (x : A → K) (ps : List (Pivot A K)) :
    l.evaluate x ps = (run ps x,ps.length*(2*l.coords.length+1)) := by
  induction ps with
  | nil => simp [evaluate,run]
  | cons p ps ih =>
    rw [evaluate,ih,l.cache_eq ok,List.length_cons,Nat.succ_mul ps.length]
    rfl

/-- A complete scan is charged even if a nonzero pivot is found early. -/
def build : List (A → K) → List (Pivot A K) × ℕ
  | [] => ([],0)
  | r::rs =>
    let ps := build rs
    let y := l.evaluate r ps.1
    let cost := ps.2 + y.2 + l.coords.length
    match l.coords.find? (fun i => decide (y.1 i ≠ 0)) with
    | none => (ps.1,cost)
    | some i => ((i,y.1)::ps.1,cost)

theorem build_spec (ok : l.Correct) (rs : List (A → K)) :
    l.build rs = (compile l.coords rs,setup l.coords rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [build,ih,l.evaluate_spec ok,compile,setup]
    split <;> rename_i h <;> rw [h]

def applyRows (rs : List (A → K)) (x : A → K) : (A → K) × ℕ :=
  let ps := l.build rs
  let y := l.evaluate x ps.1
  (l.cache fun i => x i - y.1 i, ps.2 + y.2 + l.coords.length)

theorem applyRows_spec (ok : l.Correct) (rs : List (A → K)) (x : A → K) :
    l.applyRows rs x = (x - run (compile l.coords rs) x,
      setup l.coords rs + (compile l.coords rs).length*(2*l.coords.length+1) +
      l.coords.length) := by
  rw [applyRows,l.build_spec ok,l.evaluate_spec ok,l.cache_eq ok]
  rfl

end Layout
end SharpFlow.Elimination
#print axioms SharpFlow.Elimination.Layout.applyRows_spec
