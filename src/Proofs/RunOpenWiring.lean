import RunOpenRanks

/-! The main star chain and both arms stop at the local occurrence
    count. Only the first path port needs the local-to-global map.
    Node numbers, endpoint sides, labels and durations are unchanged. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}


def steps (q : Nat) := 4*q
def links (q : Nat) := 4*steps q
def valid (q : Nat) : Bar → Prop
  | .main t => t ≤ links q
  | .arm t _ => t < steps q
  | .occ o r => o < q ∧ r ≤ 4

variable (i j k : Cl n → Var m)

def live : Node m n → Prop
  | .center v b | .leaf v b _ => valid (count i j k v) b
  | .path _ _ d => d ≤ 2
  | .clause _ => True

def frame : Node m n → Frame (Var m) (Cl n)
  | .center v _ => .center v
  | .leaf v (.main q) e =>
    if (e = true ∧ q = 0) ∨ (e = false ∧ q = links (count i j k v)) then
      .fan v (ref (.main q) e)
    else .main v (ref (.main q) e) (odd (linkAt q e / 2))
  | .leaf v (.arm t a) e => .fan v (ref (.arm t a) e)
  | .leaf v (.occ o r) e =>
    if r = 0 ∧ e = true then .entry v else .fan v (ref (.occ o r) e)
  | .path c p d =>
    if d = 0 then .path12 (value i j k c p) else
    if d = 1 then .path23 (value i j k c p) else .endpoint c p
  | .clause c => .clause c

def current (v : Var m) (t : Nat) (a : Bool) : Node m n :=
  if t = 0 then
    if a then .leaf v (.main (links (count i j k v))) false else .leaf v (.main 0) true
  else .leaf v (.arm (t-1) a) false

def peer (x : Node m n) : Event (Var m) (Cl n) → Node m n
  | .empty => x
  | .star _ r =>
    match x with
    | .center v b => .leaf v b (r == refEntry b)
    | .leaf v b _ => .center v b
    | _ => x
  | .main _ _ _ =>
    match x with
    | .leaf v (.main q) e => .leaf v (.main (if e then q-1 else q+1)) (!e)
    | _ => x
  | .middle _ _ =>
    match x with
    | .leaf v (.main _) e => .leaf v (.arm 0 (!e)) true
    | .leaf v (.arm t a) e => if e then current i j k v t a else .leaf v (.arm (t+1) a) true
    | .leaf v (.occ o r) e => .leaf v (.occ o (if e then r-1 else r+1)) (!e)
    | _ => x
  | .side _ _ u =>
    match x with
    | .leaf v (.main q) e =>
      let j := linkAt q e
      .leaf v (.arm (j/4) (odd j == odd (j/4))) true
    | .leaf v (.arm t a) true => donor v (donorIndex t a u)
    | .leaf v (.arm t a) false => .leaf v (.occ (t/4) (destination t a u)) a
    | .leaf v (.occ o r) e => .leaf v (.arm (supplyIndex o r e u) e) false
    | _ => x
  | .path1 v =>
    match x with
    | .leaf _ (.occ o _) _ => .path (get i j k v o).1 (get i j k v o).2 0
    | .path c p _ => .leaf v (.occ (slot i j k c p) 0) true
    | _ => x
  | .path2 _ =>
    match x with
    | .path c p d => .path c p (if d = 0 then 1 else 0)
    | _ => x
  | .path3 _ =>
    match x with
    | .path c p d => .path c p (if d = 1 then 2 else 1)
    | _ => x
  | .readout c p =>
    match x with
    | .clause _ => .path c p 2
    | .path .. => .clause c
    | _ => x

def net : Network (Node m n) (Var m) (Cl n) :=
  ⟨number,number_inj,side,live i j k,frame i j k,peer i j k,weight⟩

@[simp] theorem last_even (q : Nat) : odd (links q) = false := by
  simp [odd,links]
  omega

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
