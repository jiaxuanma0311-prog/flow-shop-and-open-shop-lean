import T4.SoundBase
import T4.OccTimes

namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)
  (x : V → Bool) (b : Bool)

def phase (z a : Bool) := if a then z else !z
def leg (z : Bool) := if z then 0 else 3
def free (z : Bool) := if z then 3 else 0
def ext (z : Bool) (r : Nat) := free z + 2*(r%2)
def two (z : Bool) (r : Nat) := free z + (1-r%2)
def truth (o : Pos C) := lit x (g o.1 o.2)
def readTime (o : Pos C) := Occ.read b (truth g x (o.1,0)) (truth g x (o.1,1))
  (truth g x (o.1,2)) o.2
def horizon (b : Bool) := if b then 8 else 6
def Fits := ∀ c, b = true ∨ Mixed (truth g x (c,0)) (truth g x (c,1)) (truth g x (c,2))

def rows : Mac C V → Tape (Job C V)
  | .main v r => [(posEnd v r,3,leg (x v)),(negEnd g v r,3,leg (!x v))]
  | .flip v a r =>
    let z := phase (x v) a
    [(.hub v r,3,leg z),(.tap v a r,2,two z r)]
  | .fan v a i =>
    let z := phase (x v) a
    [(.inner v a i,3,leg z),(.port v a i,1,free z + 1),
     (.tap v a (2*i),1,free z),(.tap v a (2*i+1),1,free z + 2)]
  | .tail v a i =>
    let z := phase (x v) a
    [(.inner v a i,3,free z),(.port v a (i+1),3,leg z)]
  | .a0 o =>
    let z := truth g x o
    [(.c0 o,3,Occ.a0 z),(supply g o .u,1,Occ.u0 z),(.first o,2,Occ.c z)]
  | .b0 o =>
    let z := truth g x o
    [(.c0 o,3,Occ.b0 z),(supply g o .v,1,Occ.v0 z),(supply g o .w,1,Occ.w0 z),
     (.a1 o,1,Occ.t01 z)]
  | .a2 o =>
    let z := truth g x o
    [(.c2 o,3,Occ.a2 z),(supply g o .u,1,Occ.u2 z),(.b1 o,2,Occ.t12 z)]
  | .b2 o =>
    let z := truth g x o
    [(.c2 o,3,Occ.b2 z),(supply g o .v,1,Occ.v2 z),(supply g o .w,1,Occ.w2 z)]
  | .mid o => [(.a1 o,3,Occ.a1 (truth g x o)),(.b1 o,3,Occ.b1 (truth g x o))]
  | .path o => [(.first o,4,Occ.d (truth g x o)),(.last o,2,Occ.e b (truth g x o))]
  | .clause c =>
    [(.last (c,0),2,readTime g x b (c,0)),(.last (c,1),2,readTime g x b (c,1)),
     (.last (c,2),2,readTime g x b (c,2))]

theorem erase_rows (m : Mac C V) :
    (rows g x b m).map (fun e => (e.1,e.2.1)) = edges g m := by cases m <;> rfl

omit [Catalog C] [DecidableEq C] [DecidableEq V] in
theorem read_valid (h : Fits g x b) (o : Pos C) :
    readTime g x b o + 2 ≤ horizon b ∧ Apart (Occ.e b (truth g x o)) 2 (readTime g x b o) 2 := by
  have u := Occ.read_ok (h o.1) o.2
  rw [Occ.bit_eq (fun i => truth g x (o.1,i)) o.2] at u
  exact u

theorem rows_ok (h : Fits g x b) (m : Mac C V) : OK (horizon b) (rows g x b m) := by
  have ht : 6 ≤ horizon b := by cases b <;> decide
  cases m with
  | main v r =>
    cases hx : x v <;> simp [rows,OK,leg,hx,Apart,posEnd,negEnd] <;> split_ifs <;> simp <;> omega
  | flip v a r =>
    cases hz : phase (x v) a <;> simp [rows,OK,leg,free,two,hz,Apart] <;> omega
  | fan v a i =>
    cases hz : phase (x v) a <;> simp [rows,OK,leg,free,hz,Apart] <;> omega
  | tail v a i =>
    cases hz : phase (x v) a <;> simp [rows,OK,leg,free,hz,Apart] <;> omega
  | a0 o | b0 o | a2 o | b2 o | mid o =>
    cases hz : truth g x o <;>
      simp [rows,OK,hz,Occ.a0,Occ.b0,Occ.a1,Occ.b1,Occ.a2,Occ.b2,Occ.v0,Occ.v2,Occ.u0,Occ.u2,
        Occ.w0,Occ.w2,Occ.t01,Occ.t12,Occ.c,Apart,supply,index] <;> omega
  | path o =>
    cases b <;> cases hz : truth g x o <;> simp [rows,OK,hz,Occ.d,Occ.e,Occ.c,Apart,horizon]
  | clause c =>
    obtain ⟨u,v,w⟩ := Occ.clause_ok b (truth g x (c,0)) (truth g x (c,1)) (truth g x (c,2))
    simp [rows,OK,(read_valid g x b h _).1]
    exact ⟨⟨u,v⟩,w⟩

end FinalT4
