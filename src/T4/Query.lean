import T4.Matrix
import T4.SatCost

/-! A query expands just one machine's incident list. Its constant word costs
include constructing the short lists and comparing bounded-size endpoint
records. Each supply port computes its occurrence rank by the actual scan. -/
namespace FinalT4

variable {A C V : Type}

def runLookup [BEq A] (x : A) : List (A × Nat) → Nat × Nat
  | [] => (0,1)
  | (y,p) :: ys =>
    if x == y then (p,12) else
    let t := runLookup x ys
    (t.1,t.2+12)

theorem runLookup_spec [BEq A] (x : A) (ys : List (A × Nat)) :
    (runLookup x ys).1 = (ys.lookup x).getD 0 ∧ (runLookup x ys).2 ≤ 12 * ys.length + 1 := by
  induction ys with
  | nil => exact ⟨rfl,by simp [runLookup]⟩
  | cons y ys ih =>
    rcases y with ⟨y,p⟩
    cases hy : (x == y) <;> simp [runLookup,List.lookup_cons,hy,ih.1] <;> omega

variable [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)

def runSupply (o : Pos C) (d : Role) : Job C V × Nat :=
  let u := g o.1 o.2
  let r := runRank g o
  let a := match d with | .u => u.2 | _ => !u.2
  let i := 2 * r.1 + (if d = .w then 1 else 0)
  (.port u.1 a i,r.2 + 24)

theorem runSupply_eq (o : Pos C) (d : Role) : (runSupply g o d).1 = supply g o d := by
  cases d <;> simp only [runSupply,runRank_eq,supply,index,sign]

theorem runSupply_cost [Fintype C] (o : Pos C) (d : Role) :
    (runSupply g o d).2 ≤ 124 * (Fintype.card C + 1) := by
  have h := runRank_cost g o
  simp only [runSupply]
  omega

def runEdges : Mac C V → List (Job C V × Nat) × Nat
  | .main v r =>
    let t := runK g v
    let endJob : Job C V := if r = 4*t.1 then .port v false 0 else .tap v false r
    ([(posEnd v r,3),(endJob,3)],t.2+40)
  | .flip v a r => ([(.hub v r,3),(.tap v a r,2)],40)
  | .fan v a i =>
    ([(.inner v a i,3),(.port v a i,1),(.tap v a (2*i),1),(.tap v a (2*i+1),1)],40)
  | .tail v a i => ([(.inner v a i,3),(.port v a (i+1),3)],40)
  | .a0 o =>
    let u := runSupply g o .u
    ([(.c0 o,3),(u.1,1),(.first o,2)],u.2+40)
  | .b0 o =>
    let v := runSupply g o .v
    let w := runSupply g o .w
    ([(.c0 o,3),(v.1,1),(w.1,1),(.a1 o,1)],v.2+w.2+40)
  | .a2 o =>
    let u := runSupply g o .u
    ([(.c2 o,3),(u.1,1),(.b1 o,2)],u.2+40)
  | .b2 o =>
    let v := runSupply g o .v
    let w := runSupply g o .w
    ([(.c2 o,3),(v.1,1),(w.1,1)],v.2+w.2+40)
  | .mid o => ([(.a1 o,3),(.b1 o,3)],40)
  | .path o => ([(.first o,4),(.last o,2)],40)
  | .clause c => ([(.last (c,0),2),(.last (c,1),2),(.last (c,2),2)],40)

theorem runEdges_eq (m : Mac C V) : (runEdges g m).1 = edges g m := by
  cases m <;> simp only [runEdges,edges,runK_eq,negEnd,runSupply_eq]

theorem runEdges_length (m : Mac C V) : (runEdges g m).1.length ≤ 4 := by
  cases m <;> simp [runEdges]

theorem runEdges_cost [Fintype C] (m : Mac C V) :
    (runEdges g m).2 ≤ 288 * (Fintype.card C + 1) := by
  cases m with
  | main v r =>
    have h := runK_cost g v
    simp only [runEdges]
    omega
  | a0 o | a2 o | b0 o | b2 o =>
    have hu := runSupply_cost g o .u
    have hv := runSupply_cost g o .v
    have hw := runSupply_cost g o .w
    simp only [runEdges]
    omega
  | _ => simp only [runEdges]; omega

def query (m : M g) (j : J g) : Nat × Nat :=
  let es := runEdges g m.val
  let t := runLookup j.val es.1
  (t.1, es.2+t.2+4)

theorem query_eq (m : M g) (j : J g) : (query g m j).1 = raw g m j := by
  simp only [query,raw,runEdges_eq,(runLookup_spec _ _).1]

theorem query_cost [Fintype C] (m : M g) (j : J g) :
    (query g m j).2 ≤ 1000 * (Fintype.card C + 1) := by
  have h₁ := runEdges_cost g m.val
  have h₂ := runEdges_length g m.val
  have h₃ := (runLookup_spec j.val (runEdges g m.val).1).2
  simp only [query]
  omega

end FinalT4
