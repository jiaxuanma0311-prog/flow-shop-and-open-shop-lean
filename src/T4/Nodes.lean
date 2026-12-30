import T4.Sat
import T4.Line

namespace FinalT4

abbrev Pos (C : Type) := C × Fin 3
inductive Mac (C V : Type) where
  | main (v : V) (r : Nat)
  | flip (v : V) (a : Bool) (r : Nat)
  | fan (v : V) (a : Bool) (i : Nat)
  | tail (v : V) (a : Bool) (i : Nat)
  | a0 (o : Pos C)
  | b0 (o : Pos C)
  | a2 (o : Pos C)
  | b2 (o : Pos C)
  | mid (o : Pos C)
  | path (o : Pos C)
  | clause (c : C)
  deriving DecidableEq

inductive Job (C V : Type) where
  | port (v : V) (a : Bool) (i : Nat)
  | tap (v : V) (a : Bool) (r : Nat)
  | hub (v : V) (r : Nat)
  | inner (v : V) (a : Bool) (i : Nat)
  | c0 (o : Pos C)
  | c2 (o : Pos C)
  | a1 (o : Pos C)
  | b1 (o : Pos C)
  | first (o : Pos C)
  | last (o : Pos C)
  deriving DecidableEq

variable {C V : Type} [Catalog C] [DecidableEq V] (g : Formula C V)
def mLive : Mac C V → Prop
  | .main v r => r ≤ 4*k g v
  | .flip v _ r => r < 4*k g v
  | .fan v _ i | .tail v _ i => i < 2*k g v
  | _ => True

def jLive : Job C V → Prop
  | .port v _ i => i ≤ 2*k g v
  | .tap v _ r | .hub v r => r < 4*k g v
  | .inner v _ i => i < 2*k g v
  | _ => True

abbrev M := Subtype (mLive g)
abbrev J := Subtype (jLive g)

def posEnd (v : V) (r : Nat) : Job C V :=
  if r=0 then .port v true 0 else .tap v true (r-1)
def negEnd (v : V) (r : Nat) : Job C V :=
  if r=4*k g v then .port v false 0 else .tap v false r

def src (v : V) (a : Bool) (i : Nat) : Mac C V :=
  if i=0 then .main v (if a then 0 else 4*k g v) else .tail v a (i-1)
def partner (v : V) (a : Bool) (r : Nat) : Mac C V := .main v (if a then r+1 else r)

variable [DecidableEq C]
inductive Role where | u | v | w deriving DecidableEq

def sign (o : Pos C) : Role → Bool
  | .u => (g o.1 o.2).2
  | _ => !(g o.1 o.2).2
def index (o : Pos C) (d : Role) : Nat :=
  2 * rank g o + (if d = .w then 1 else 0)
def supply (o : Pos C) (d : Role) : Job C V :=
  .port (g o.1 o.2).1 (sign g o d) (index g o d)

end FinalT4
