import CurrentCostOpenProgram
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

/-- Untyped records use tagged pairs. Lists are terminated by nil.
Tuples and lists do not carry programs or function-valued fields. -/
inductive W
  | nil
  | nat (x : Nat)
  | bit (x : Bool)
  | pair (a b : W)
  deriving DecidableEq

def W.num : W → Nat | .nat i => i | _ => 0
def W.ok : W → Bool | .bit a => a | _ => false
def W.fst : W → W | .pair a _ => a | _ => .nil
def W.snd : W → W | .pair _ b => b | _ => .nil
def W.list : W → List W | .pair a b => a :: b.list | _ => []
def seq : List W → W | [] => .nil | x::xs => .pair x (seq xs)
@[simp] theorem list_seq (xs : List W) : (seq xs).list = xs := by
  induction xs <;> simp_all [seq,W.list]

/-- Generic array programs. The dimension n is supplied in unary.
The only ranges are affine in n or the length of an existing list.
All subprograms, including loop bodies, are fixed syntax trees. -/
inductive P where
  | arg
  | dim
  | lit (k : Nat)
  | flag (b : Bool)
  | nil
  | pair (a b : P)
  | l (a : P)
  | r (a : P)
  | add (a b : P)
  | sub (a b : P)
  | mul (a b : P)
  | div (a b : P)
  | mod (a b : P)
  | eq (a b : P)
  | lt (a b : P)
  | le (a b : P)
  | neg (a : P)
  | both (a b : P)
  | either (a b : P)
  | branch (c a b : P)
  | len (a : P)
  | rangeN (mult extra : Nat)
  | rangeL (a : P) (mult extra : Nat)
  | index (a b fallback : P)
  | pos (a b : P)
  | mem (a b : P)
  | dedup (a : P)
  | sum (a : P)
  | cat (a b : P)
  | map (a body : P)
  | flat (a body : P)
  | keep (a body : P)
  | bind (a body : P)

def P.go (n : Nat) : P → W → W
  | .arg,x => x
  | .dim,_ => .nat n
  | .lit k,_ => .nat k
  | .flag b,_ => .bit b
  | .nil,_ => .nil
  | .pair a b,x => .pair (a.go n x) (b.go n x)
  | .l a,x => (a.go n x).fst
  | .r a,x => (a.go n x).snd
  | .add a b,x => .nat ((a.go n x).num + (b.go n x).num)
  | .sub a b,x => .nat ((a.go n x).num - (b.go n x).num)
  | .mul a b,x => .nat ((a.go n x).num * (b.go n x).num)
  | .div a b,x => .nat ((a.go n x).num / (b.go n x).num)
  | .mod a b,x => .nat ((a.go n x).num % (b.go n x).num)
  | .eq a b,x => .bit (decide (a.go n x = b.go n x))
  | .lt a b,x => .bit (decide ((a.go n x).num < (b.go n x).num))
  | .le a b,x => .bit (decide ((a.go n x).num ≤ (b.go n x).num))
  | .neg a,x => .bit (!(a.go n x).ok)
  | .both a b,x => .bit ((a.go n x).ok && (b.go n x).ok)
  | .either a b,x => .bit ((a.go n x).ok || (b.go n x).ok)
  | .branch c a b,x => if (c.go n x).ok then a.go n x else b.go n x
  | .len a,x => .nat (a.go n x).list.length
  | .rangeN k d,_ => seq ((List.range (k*n+d)).map W.nat)
  | .rangeL a k d,x => seq ((List.range (k*(a.go n x).list.length+d)).map W.nat)
  | .index a b fallback,x => ((a.go n x).list[(b.go n x).num]?).getD (fallback.go n x)
  | .pos a b,x => .nat (rank (a.go n x) (b.go n x).list)
  | .mem a b,x => .bit (decide (a.go n x ∈ (b.go n x).list))
  | .dedup a,x => seq (distinctList (a.go n x).list)
  | .sum a,x => .nat (((a.go n x).list.map W.num).sum)
  | .cat a b,x => seq ((a.go n x).list ++ (b.go n x).list)
  | .map a body,x => seq ((a.go n x).list.map (fun y => body.go n (.pair x y)))
  | .flat a body,x => seq ((a.go n x).list.flatMap (fun y => (body.go n (.pair x y)).list))
  | .keep a body,x => seq ((a.go n x).list.filter (fun y => (body.go n (.pair x y)).ok))
  | .bind a body,x => body.go n (a.go n x)

def P.tag (k : Nat) (a : P) := P.pair (.lit k) a
def P.test (a : P) (k : Nat) := P.eq a.l (.lit k)
def P.one (a : P) := a.pair .nil
def P.two (a b : P) := a.pair b.one
def P.three (a b c : P) := a.pair (b.two c)
def P.four (a b c d : P) := a.pair (b.three c d)
def P.digit (a : P) := a.branch (.lit 1) (.lit 0)
def P.odd (a : P) := (a.mod (.lit 2)).eq (.lit 1)
def P.pack (a b : P) := ((a.add b).mul (a.add b)).add a

def codeList {A : Type} (f : A → W) (xs : List A) := seq (xs.map f)
def codePair {A B : Type} (f : A → W) (g : B → W) (z : A × B) := W.pair (f z.1) (g z.2)
def idx {m} (v : Fin m) := W.nat v.val
def codeArray {m : Nat} {A : Type} (f : A → W) (u : Fin m → A) :=
  seq (List.ofFn (fun i => f (u i)))
def codeBar : Bar → W
  | .main q => .pair (.nat 0) (.nat q)
  | .arm t a => .pair (.nat 1) (.pair (.nat t) (.bit a))
  | .occ o r => .pair (.nat 2) (.pair (.nat o) (.nat r))
def codeNode {m n : Nat} : Node m n → W
  | .center v b => .pair (.nat 0) (.pair (idx v) (codeBar b))
  | .leaf v b e => .pair (.nat 1) (.pair (idx v) (.pair (codeBar b) (.bit e)))
  | .path c p d => .pair (.nat 2) (.pair (idx c) (.pair (idx p) (.nat d)))
  | .clause c => .pair (.nat 3) (idx c)
def codeEvent {m n : Nat} : Event (Var m) (Cl n) → W
  | .empty => .pair (.nat 0) .nil
  | .star v r => .pair (.nat 1) (.pair (idx v) (.bit r))
  | .main v r u => .pair (.nat 2) (.pair (idx v) (.pair (.bit r) (.bit u)))
  | .middle v r => .pair (.nat 3) (.pair (idx v) (.bit r))
  | .side v r u => .pair (.nat 4) (.pair (idx v) (.pair (.bit r) (.bit u)))
  | .path1 v => .pair (.nat 5) (idx v)
  | .path2 v => .pair (.nat 6) (idx v)
  | .path3 v => .pair (.nat 7) (idx v)
  | .readout c p => .pair (.nat 8) (.pair (idx c) (idx p))
def codeFrame {m n : Nat} : Frame (Var m) (Cl n) → W
  | .empty => .pair (.nat 0) .nil
  | .center v => .pair (.nat 1) (idx v)
  | .main v r u => .pair (.nat 2) (.pair (idx v) (.pair (.bit r) (.bit u)))
  | .fan v r => .pair (.nat 3) (.pair (idx v) (.bit r))
  | .entry v => .pair (.nat 4) (idx v)
  | .path12 v => .pair (.nat 5) (idx v)
  | .path23 v => .pair (.nat 6) (idx v)
  | .endpoint c p => .pair (.nat 7) (.pair (idx c) (idx p))
  | .clause c => .pair (.nat 8) (idx c)

abbrev ax := codePair (codePair W.bit W.nat) (@idx 3)
abbrev ed := codePair W.nat W.nat
abbrev recd := codePair ed W.nat
abbrev spot {n : Nat} := codePair (@idx (n+1)) (@idx 3)
abbrev col {n m : Nat} := @codeArray (n+1) (Var m) idx
abbrev dat {n m : Nat} := codePair (@col n m) (codePair (@col n m) (@col n m))
abbrev cm {n m : Nat} := @codeArray (n+1) (Literal m) (codePair idx W.bit)
abbrev rawC {n : Nat} := @codeArray (n+1) (Nat × Bool) (codePair W.nat W.bit)

@[simp] theorem codeList_read {A} (f : A → W) (xs : List A) :
    (codeList f xs).list = xs.map f := list_seq _

theorem map_rank {A} [DecidableEq A] {f : A → W} (inj : Function.Injective f)
    (x : A) (xs : List A) : rank (f x) (xs.map f) = rank x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [rank,inj.eq_iff,ih]

theorem map_distinct {A} [DecidableEq A] {f : A → W} (inj : Function.Injective f)
    (xs : List A) : distinctList (xs.map f) = (distinctList xs).map f := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have a : f y ∈ ys.map f ↔ y ∈ ys := by simp [inj.eq_iff]
    by_cases h : y ∈ ys <;> simp [distinctList,a,h,ih]

theorem injPair {A B} {f : A → W} {g : B → W} (u : Function.Injective f)
    (v : Function.Injective g) : Function.Injective (codePair f g) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [codePair,u.eq_iff,v.eq_iff] at h
  exact Prod.ext h.1 h.2

theorem injIdx {m} : Function.Injective (@idx m) := by
  intro a b h
  exact Fin.ext (W.nat.inj h)

theorem injEd : Function.Injective ed := injPair (@W.nat.inj) (@W.nat.inj)
theorem injAx : Function.Injective ax := injPair (injPair (@W.bit.inj) (@W.nat.inj)) injIdx

theorem read_array {m : Nat} {A} (f : A → W) (v : Fin m → A) (c : Fin m) (fallback : W) :
    ((codeArray f v).list[c.val]?).getD fallback = f (v c) := by
  simp only [codeArray,list_seq,List.getElem?_ofFn,c.isLt,dif_pos,Option.getD_some]

theorem enum (m : Nat) : (allFin m).map idx = (List.range m).map W.nat := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [idx,allFin]

theorem nat_at (x : W) (n i : Nat) : (P.lit i).go n x = W.nat i := rfl
theorem flag_at (x : W) (n : Nat) (a : Bool) : (P.flag a).go n x = W.bit a := rfl
theorem tag_at (x : W) (n i : Nat) (p : P) :
    (P.tag i p).go n x = .pair (.nat i) (p.go n x) := rfl
theorem odd_at {n q : Nat} {x : W} {a : P} (h : a.go n x = .nat q) :
    a.odd.go n x = .bit (odd q) := by simp [P.odd,P.go,h,W.num,odd]
theorem digit_at {n : Nat} {x : W} {b : Bool} {a : P} (h : a.go n x = .bit b) :
    a.digit.go n x = .nat (digit b) := by cases b <;> simp [P.digit,P.go,h,W.ok,digit]
theorem pack_at {n p q : Nat} {x : W} {a b : P}
    (ha : a.go n x = .nat p) (hb : b.go n x = .nat q) :
    (a.pack b).go n x = .nat (pack p q) := by simp [P.pack,P.go,ha,hb,W.num,pack]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform

