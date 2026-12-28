import RouteRanking
namespace SharpFlow.Choices
variable {n P : ℕ} (a : Choices n P)

/-- The second component counts comparisons of machine keys. -/
def insertVisit (v : Visit) : List Visit → List Visit × ℕ
  | [] => ([v],0)
  | x::xs =>
    if a.key v ≤ a.key x then (v::x::xs,1) else
      let z := insertVisit v xs
      (x::z.1,z.2+1)

theorem insertVisit_spec (v : Visit) (xs : List Visit) :
    (a.insertVisit v xs).1 = xs.orderedInsert (fun x y => a.key x ≤ a.key y) v ∧
    (a.insertVisit v xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [insertVisit,List.orderedInsert]
  | cons x xs ih =>
    by_cases h : a.key v ≤ a.key x
    · simp [insertVisit,List.orderedInsert,h]
    simp [insertVisit,List.orderedInsert,h,ih.1,ih.2]

def orderCost : List Visit → List Visit × ℕ
  | [] => ([],0)
  | x::xs =>
    let tail := orderCost xs
    let next := a.insertVisit x tail.1
    (next.1,tail.2+next.2)

theorem orderCost_spec (xs : List Visit) :
    (a.orderCost xs).1 = xs.insertionSort (fun x y => a.key x ≤ a.key y) ∧
    2*(a.orderCost xs).2 + xs.length ≤ xs.length^2 := by
  induction xs with
  | nil => simp [orderCost,List.insertionSort]
  | cons x xs ih =>
    have step := a.insertVisit_spec x (a.orderCost xs).1
    have len : (a.orderCost xs).1.length = xs.length := by
      rw [ih.1,List.length_insertionSort]
    have bound := step.2.trans_eq len
    rw [orderCost]
    constructor
    · simpa only [List.insertionSort,ih.1] using step.1
    simp only [List.length_cons,add_pow_two]
    omega

/-- The output is an explicit matrix in machine-major order.
    The counter records only the comparisons in the sorting phase. -/
def emit : List (List ℕ) × ℕ :=
  let (vs,c) := a.orderCost a.roster
  let m := vs.length
  let jobs := List.range n
  (vs.map (fun v => jobs.map fun j =>
    if v.job = j then work m n (a.power v) else 1),c)

theorem emit_spec (spectrum : a.fullSpectrum) :
    a.emit.1 = (List.range a.count).map
      (fun i => (List.range n).map ((a.routes spectrum).matrix i)) ∧
    2*a.emit.2 + a.count ≤ a.count^2 := by
  have s : (a.orderCost a.roster).1 = a.ordered := (a.orderCost_spec a.roster).1
  have len : (a.orderCost a.roster).1.length = a.count := by
    rw [s,a.ordered_eq,List.length_map,List.length_range]
  constructor
  · simp only [emit,len,s,a.ordered_eq,List.length_map,List.length_range,List.map_map]
    rfl
  simpa only [emit,a.roster_length] using (a.orderCost_spec a.roster).2

end SharpFlow.Choices
