import T4.Output

/-!
A uniform list program for the reduction. Types are indexed by the source only
to type-check array bounds and erase membership witnesses. The instruction
set has no arbitrary function or supplied time annotation as an instruction.
Numeric registers in these comprehensions denote counts (unary size).
-/
namespace FinalT4.Uniform

structure Input where
  n : Nat
  m : Nat
  f : Formula (Fin n) (Fin m)

abbrev Sorts := Input → Type
abbrev Fn (A B : Sorts) := (i : Input) → A i → B i
abbrev One : Sorts := fun _ => Unit
abbrev Num : Sorts := fun _ => Nat
abbrev Vec (A : Sorts) : Sorts := fun i => List (A i)
abbrev Pair (A B : Sorts) : Sorts := fun i => A i × B i
abbrev Cl : Sorts := fun i => Fin i.n × Bool
abbrev Va : Sorts := fun i => Fin i.m ⊕ Option (Fin i.n)
abbrev Oc : Sorts := fun i => Pos (Cl i)
abbrev Ma : Sorts := fun i => Mac (Cl i) (Va i)
abbrev Jo : Sorts := fun i => Job (Cl i) (Va i)
abbrev Mat : Sorts := fun _ => List (List Nat)

-- In this finite table the only non-local operands are an occurrence rank
-- and a variable count. The caller supplies the programs for them.
def links {C V : Type} (g : Formula C V) (cnt : V → Nat) (ord : Pos C → Nat)
    (m : Mac C V) : List (Job C V × Nat) :=
  let leaf (o : Pos C) (d : Role) : Job C V :=
    .port (g o.1 o.2).1 (sign g o d) (2*ord o + if d=.w then 1 else 0)
  match m with
  | .main v r => [(posEnd v r,3),((if r=4*cnt v then .port v false 0 else .tap v false r),3)]
  | .flip v a r => [(.hub v r,3),(.tap v a r,2)]
  | .fan v a i => [(.inner v a i,3),(.port v a i,1),(.tap v a (2*i),1),(.tap v a (2*i+1),1)]
  | .tail v a i => [(.inner v a i,3),(.port v a (i+1),3)]
  | .a0 o => [(.c0 o,3),(leaf o .u,1),(.first o,2)]
  | .b0 o => [(.c0 o,3),(leaf o .v,1),(leaf o .w,1),(.a1 o,1)]
  | .a2 o => [(.c2 o,3),(leaf o .u,1),(.b1 o,2)]
  | .b2 o => [(.c2 o,3),(leaf o .v,1),(leaf o .w,1)]
  | .mid o => [(.a1 o,3),(.b1 o,3)]
  | .path o => [(.first o,4),(.last o,2)]
  | .clause c => [(.last (c,0),2),(.last (c,1),2),(.last (c,2),2)]

def rect {A B : Type} [DecidableEq A] [DecidableEq B]
    (a : List A) (b : List B) (p : A → B → Nat) : List (List Nat) :=
  let ix : List ((A ⊕ B) × Fin 3) := (a.map Sum.inl ++ b.map Sum.inr) ×ˢ List.finRange 3
  ix.map fun u => ix.map fun v =>
    match u,v with
    | (.inl m,r),(.inl n,s) =>
      if m=n ∧ shift r s < 6-(b.map (p m)).sum then 1 else 0
    | (.inr j,r),(.inr k,s) =>
      if j=k ∧ shift r s < 6-(a.map (fun m => p m j)).sum then 1 else 0
    | (.inl m,r),(.inr j,s) | (.inr j,r),(.inl m,s) => if r=s then p m j else 0

def table (ms : Fn One (Vec Ma)) (js : Fn One (Vec Jo))
    (cost : Fn (Pair Ma Jo) Num) : Fn One Mat := fun i _ =>
  rect (ms i ()) (js i ()) (fun x y => cost i (x,y))

/-- Bounded comprehensions. The first three enumerations use two tags per
clause, one extra tag per variable kind, and three positions per clause.
A block emits seven linear ranges. A mark copies a fixed list of six tags.
All operations on lists are scans, never iterated feedback. -/
inductive Code : {A B : Sorts} → Fn A B → Prop
  | variables : Code (A:=One) (B:=Vec Va) (fun _ _ => Catalog.ls)
  | clauses : Code (A:=One) (B:=Vec Cl) (fun _ _ => Catalog.ls)
  | occurrences : Code (A:=One) (B:=Vec Oc) (fun _ _ => positions)
  | select {os : Fn One (Vec Oc)} : Code os →
      Code (A:=Va) (B:=Vec Oc) (fun i v =>
        (os i ()).filter fun o => decide ((transform i.f o.1 o.2).1 = v))
  | count {l : Fn Va (Vec Oc)} : Code l →
      Code (A:=Va) (B:=Num) (fun i v => (l i v).length)
  | number {l : Fn Va (Vec Oc)} : Code l →
      Code (A:=Oc) (B:=Num) (fun i o => @List.idxOf (Oc i) instBEqOfDecidableEq o (l i (transform i.f o.1 o.2).1))
  | machines {q : Fn Va Num} : Code q →
      Code (A:=Va) (B:=Vec Ma) (fun i v => mChunk v (q i v))
  | jobs {q : Fn Va Num} : Code q →
      Code (A:=Va) (B:=Vec Jo) (fun i v => jChunk v (q i v))
  | mTags : Code (A:=Oc) (B:=Vec Ma) (fun _ o => mMarks o)
  | jTags : Code (A:=Oc) (B:=Vec Jo) (fun _ o => jMarks o)
  | cTags : Code (A:=Cl) (B:=Ma) (fun _ c => .clause c)
  | append {A B : Sorts} {l r : Fn A (Vec B)} : Code l → Code r →
      Code (A:=A) (B:=Vec B) (fun i a => l i a ++ r i a)
  | map {A B C : Sorts} {l : Fn A (Vec B)} {f : Fn B C} : Code l → Code f →
      Code (A:=A) (B:=Vec C) (fun i a => (l i a).map (f i))
  | flat {A B C : Sorts} {l : Fn A (Vec B)} {f : Fn B (Vec C)} : Code l → Code f →
      Code (A:=A) (B:=Vec C) (fun i a => (l i a).flatMap (f i))
  | lookup {c : Fn Va Num} {r : Fn Oc Num} : Code c → Code r →
      Code (A:=Pair Ma Jo) (B:=Num) (fun i e =>
        ((links (transform i.f) (c i) (r i) e.1).lookup e.2).getD 0)
  | grid {a : Fn One (Vec Ma)} {b : Fn One (Vec Jo)} {q : Fn (Pair Ma Jo) Num} :
      Code a → Code b → Code q → Code (A:=One) (B:=Mat) (table a b q)

def ms : Fn One (Vec Ma) := fun i _ => mList (transform i.f)
def js : Fn One (Vec Jo) := fun i _ => jList (transform i.f)
def weight : Fn (Pair Ma Jo) Num := fun i e =>
  ((edges (transform i.f) e.1).lookup e.2).getD 0

theorem source_code : Code (A:=One) (B:=Mat) (table ms js weight) := by
  have occ := Code.select Code.occurrences
  have ct := Code.count occ
  refine Code.grid ?_ ?_ ?_
  · exact Code.append (Code.append (Code.flat Code.variables (Code.machines ct))
      (Code.flat Code.occurrences Code.mTags)) (Code.map Code.clauses Code.cTags)
  · exact Code.append (Code.flat Code.variables (Code.jobs ct))
      (Code.flat Code.occurrences Code.jTags)
  · exact Code.lookup ct (Code.number occ)

end FinalT4.Uniform
