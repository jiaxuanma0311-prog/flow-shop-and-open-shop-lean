import OpenNetwork

/-! A uniform polynomial allocation. For simplicity every variable
reserves one occurrence block for every position of every clause.
Only the actual variable at that position is connected to the path. -/

namespace FlowShop.OpenShop.Global.Assembly.Construction

abbrev Var (m : Nat) := Fin m
abbrev Cl (n : Nat) := Fin (n+1)
abbrev Port := Fin 3

inductive Bar where
  | main (q : Nat)
  | arm (t : Nat) (a : Bool)
  | occ (o r : Nat)

inductive Node (m n : Nat) where
  | center (v : Var m) (b : Bar)
  | leaf (v : Var m) (b : Bar) (entry : Bool)
  | path (c : Cl n) (p : Port) (d : Nat)
  | clause (c : Cl n)

variable {m n : Nat}

def pack (x y : Nat) := (x+y)*(x+y) + x

theorem separated {x y u v : Nat} (h : x+y < u+v) : pack x y < pack u v := by
  have u2 : (x+y)*(x+y+1) < (u+v)*(u+v) := by
    have s := Nat.mul_lt_mul_of_pos_right h (show 0 < x+y+1 by omega)
    exact Nat.lt_of_lt_of_le s (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_succ] at u2
  unfold pack
  omega

@[simp] theorem pack_eq {x y u v : Nat} : pack x y = pack u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have s : x+y = u+v := by
      rcases Nat.lt_trichotomy (x+y) (u+v) with a|a|a
      · exact (Nat.ne_of_lt (separated a) h).elim
      · exact a
      · exact (Nat.ne_of_lt (separated a) h.symm).elim
    unfold pack at h
    rw [s] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

def digit (b : Bool) : Nat := if b then 1 else 0
def odd (t : Nat) : Bool := decide (t%2 = 1)

def barId : Bar → Nat
  | .main q => 4*q
  | .arm t a => 4*t + 1 + digit a
  | .occ o r => 4*pack o r + 3

@[simp] theorem bar_eq {b d : Bar} : barId b = barId d ↔ b = d := by
  constructor
  · intro h
    cases b <;> cases d
    case occ.occ o r p q =>
      have eq : pack o r = pack p q := by simp only [barId] at h; omega
      obtain ⟨rfl,rfl⟩ := pack_eq.mp eq
      rfl
    all_goals simp [barId,digit] at h ⊢
    all_goals repeat' split at h
    all_goals try simp_all
    all_goals omega
  · rintro rfl
    rfl

def number : Node m n → Nat
  | .center v b => pack 0 (pack v.val (barId b))
  | .leaf v b e => pack 1 (pack v.val (pack (barId b) (digit e)))
  | .path c p d => pack 2 (pack c.val (pack p.val d))
  | .clause c => pack 3 c.val

theorem number_inj {x y : Node m n} (h : number x = number y) : x = y := by
  cases x <;> cases y <;> simp [number,Fin.val_inj] at h ⊢
  all_goals try exact h
  rename_i _ _ e _ _ f
  cases e <;> cases f <;> simp_all [digit]

def total (n : Nat) := 3*(n+1)
def steps (n : Nat) := 4*total n
def links (n : Nat) := 4*steps n

def valid (n : Nat) : Bar → Prop
  | .main q => q ≤ links n
  | .arm t _ => t < steps n
  | .occ o r => o < total n ∧ r ≤ 4

def live : Node m n → Prop
  | .center _ b | .leaf _ b _ => valid n b
  | .path _ _ d => d ≤ 2
  | .clause _ => True

def bank : Bar → Bool
  | .main q | .occ _ q => odd q
  | .arm t _ => !(odd t)

def side : Node m n → Bool
  | .center _ b => !(bank b)
  | .leaf _ b _ => bank b
  | .path _ _ d => !(odd d)
  | .clause _ => false

def armRef (t : Nat) (a : Bool) := if a then odd t else !(odd t)
def refEntry : Bar → Bool
  | .main q | .occ _ q => !(odd q)
  | .arm t a => armRef t a

def ref (b : Bar) (e : Bool) := if e then refEntry b else !(refEntry b)
def linkAt (q : Nat) (e : Bool) := if e then q-1 else q

def encode (c : Cl n) (p : Port) : Nat := 3*c.val + p.val
def clauseOf (n o : Nat) : Cl n := ⟨(o/3)%(n+1), Nat.mod_lt _ (by omega)⟩
def portOf (o : Nat) : Port := ⟨o%3,Nat.mod_lt _ (by decide)⟩

theorem encode_lt (c : Cl n) (p : Port) : encode c p < total n := by
  unfold encode total
  omega

@[simp] theorem clause_encode (c : Cl n) (p : Port) : clauseOf n (encode c p) = c := by
  apply Fin.ext
  change (encode c p/3)%(n+1) = c.val
  have a : encode c p/3 = c.val := by unfold encode; omega
  rw [a,Nat.mod_eq_of_lt c.isLt]

@[simp] theorem port_encode (c : Cl n) (p : Port) : portOf (encode c p) = p := by
  apply Fin.ext
  change encode c p%3 = p.val
  unfold encode
  omega

def value (i j k : Cl n → Var m) (c : Cl n) (p : Port) := pick p (i c) (j c) (k c)

def frame (i j k : Cl n → Var m) : Node m n → Frame (Var m) (Cl n)
  | .center v _ => .center v
  | .leaf v (.main q) e =>
    if (e = true ∧ q = 0) ∨ (e = false ∧ q = links n) then
      .fan v (ref (.main q) e)
    else .main v (ref (.main q) e) (odd (linkAt q e / 2))
  | .leaf v (.arm t a) e => .fan v (ref (.arm t a) e)
  | .leaf v (.occ o r) e =>
    if r = 0 ∧ e = true then .entry v else .fan v (ref (.occ o r) e)
  | .path c p d =>
    if d = 0 then .path12 (value i j k c p) else
    if d = 1 then .path23 (value i j k c p) else .endpoint c p
  | .clause c => .clause c

/- The two ports at extension step t use separate links of the same
parity. The endpoint on the opposite side supplies the spare slot. -/
def donorIndex (t : Nat) (a u : Bool) := 4*t + 2*digit u + digit (armRef t a)
def donor (v : Var m) (q : Nat) : Node m n :=
  if odd q = odd (q/4) then .leaf v (.main q) false else .leaf v (.main (q+1)) true

def current (v : Var m) (t : Nat) (a : Bool) : Node m n :=
  if t = 0 then
    if a then .leaf v (.main (links n)) false else .leaf v (.main 0) true
  else .leaf v (.arm (t-1) a) false

/- At each K_{2,2}, the bit u selects a matching. The supply arm equals
the occurrence leaf's entry bit. The step parity is the occurrence side. -/
def memberBit (r : Nat) (e : Bool) := decide ((if e then 3 else 2) ≤ r)
def supplyIndex (o r : Nat) (e u : Bool) :=
  4*o + 2*digit (phase (memberBit r e) u) + digit (odd r)
def destination (t : Nat) (a u : Bool) :=
  digit (odd t) + 2*digit (phase (odd (t/2)) u) + if a && !(odd t) then 2 else 0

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
    | .leaf v (.arm t a) e => if e then current v t a else .leaf v (.arm (t+1) a) true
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
    | .leaf _ (.occ o _) _ => .path (clauseOf n o) (portOf o) 0
    | .path c p _ => .leaf v (.occ (encode c p) 0) true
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

def weight : Node m n → Node m n → Nat
  | .center ..,_ | _,.center .. => 3
  | .path _ _ 0,.path _ _ 1 | .path _ _ 1,.path _ _ 0 => 4
  | .path ..,_ | _,.path .. => 2
  | .leaf _ (.main _) _,.leaf _ (.main _) _ => 2
  | _,_ => 1

def net (i j k : Cl n → Var m) : Network (Node m n) (Var m) (Cl n) :=
  ⟨number,number_inj,side,live,frame i j k,peer,weight⟩

end FlowShop.OpenShop.Global.Assembly.Construction
