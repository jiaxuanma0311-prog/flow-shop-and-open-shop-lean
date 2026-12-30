import RunOpenQueries

/-! A probe first reads the local chain length and, where needed,
    translates a path endpoint in one direction. The remaining wiring
    predicates use only bounded records and indexed clause values. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

open FlowShop.OpenShop.Global.Assembly.Construction.Work
variable (i j k : Cl n → Var m)

def qRun : Node m n → Timed Nat
  | .center v _ | .leaf v _ _ => getCount i j k v
  | _ => (0,0)

def sRun : Node m n → Timed Nat
  | .path c p _ => getSlot i j k c p
  | _ => (0,0)

def zRun : Node m n → Event (Var m) (Cl n) → Timed (Place n)
  | .leaf _ (.occ o _) _, .path1 v => getPlace i j k v o
  | _,_ => ((⟨0,by omega⟩,0),0)

def alive (q₀ : Nat) : Node m n → Prop
  | .center _ b | .leaf _ b _ => valid q₀ b
  | .path _ _ d => d ≤ 2
  | .clause _ => True

def shape (q₀ : Nat) : Node m n → Frame (Var m) (Cl n)
  | .center v _ => .center v
  | .leaf v (.main q) e =>
    if (e = true ∧ q = 0) ∨ (e = false ∧ q = links q₀) then
      .fan v (ref (.main q) e)
    else .main v (ref (.main q) e) (odd (linkAt q e / 2))
  | .leaf v (.arm t a) e => .fan v (ref (.arm t a) e)
  | .leaf v (.occ o r) e =>
    if r = 0 ∧ e = true then .entry v else .fan v (ref (.occ o r) e)
  | .path c p d =>
    if d = 0 then .path12 (value i j k c p) else
    if d = 1 then .path23 (value i j k c p) else .endpoint c p
  | .clause c => .clause c

def now (q₀ : Nat) (v : Var m) (t : Nat) (a : Bool) : Node m n :=
  if t = 0 then
    if a then .leaf v (.main (links q₀)) false else .leaf v (.main 0) true
  else .leaf v (.arm (t-1) a) false

def other (q₀ s : Nat) (z : Place n) (x : Node m n) : Event (Var m) (Cl n) → Node m n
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
    | .leaf v (.arm t a) e => if e then now q₀ v t a else .leaf v (.arm (t+1) a) true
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
    | .leaf _ (.occ _ _) _ => .path z.1 z.2 0
    | .path _ _ _ => .leaf v (.occ s 0) true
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


instance decAlive (t : Nat) (x : Node m n) : Decidable (alive t x) := by
  cases x <;> simp only [alive] <;> infer_instance

abbrev Info (m n : Nat) := Bool × Frame (Var m) (Cl n) × Node m n

def probe (x : Node m n) (a : Event (Var m) (Cl n)) : Timed (Info m n) :=
  let q := qRun i j k x
  let s := sRun i j k x
  let z := zRun i j k x a
  ((decide (alive q.1 x),shape i j k q.1 x, other q.1 s.1 z.1 x a),q.2+s.2+z.2+1)

theorem probe_live (x : Node m n) (a : Event (Var m) (Cl n)) :
    (probe i j k x a).1.1 = true ↔ live i j k x := by
  simp only [probe,decide_eq_true_eq]
  cases x <;> simp only [alive,live,qRun,(count_spec _ _ _ _).1]

theorem probe_frame (x : Node m n) (a : Event (Var m) (Cl n)) :
    (probe i j k x a).1.2.1 = frame i j k x := by
  cases x with
  | leaf v b e =>
    cases b <;> simp only [probe,shape,frame,qRun,(count_spec _ _ _ _).1]
  | _ => rfl

theorem probe_peer (x : Node m n) (a : Event (Var m) (Cl n)) :
    (probe i j k x a).1.2.2 = peer i j k x a := by
  cases x with
  | leaf v b e =>
    cases b <;> cases a <;> first
      | rfl
      | simp only [probe,other,peer,qRun,sRun,zRun,current,now,
          (count_spec _ _ _ _).1,(slot_spec _ _ _ _ _).1,(place_spec _ _ _ _ _).1]
  | path c p d =>
    cases a <;> first | rfl | simp only [probe,other,peer,sRun,(slot_spec _ _ _ _ _).1]
  | _ => cases a <;> rfl

theorem probe_cost (x : Node m n) (a : Event (Var m) (Cl n)) :
    (probe i j k x a).2 ≤ 9*total n + 1 := by
  have b : (qRun i j k x).2 ≤ 3*total n := by
    cases x <;> first | exact (count_spec _ _ _ _).2 | exact Nat.zero_le _
  have c : (sRun i j k x).2 ≤ 3*total n := by
    cases x <;> first | exact (slot_spec _ _ _ _ _).2 | exact Nat.zero_le _
  have d : (zRun i j k x a).2 ≤ 3*total n := by
    cases x with
    | leaf v bar e =>
      cases bar <;> cases a <;> first | exact (place_spec _ _ _ _ _).2 | exact Nat.zero_le _
    | _ => exact Nat.zero_le _
  simp only [probe]
  omega

#print axioms probe_peer

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
