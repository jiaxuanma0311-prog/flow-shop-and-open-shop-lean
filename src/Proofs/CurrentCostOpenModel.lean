import CurrentCostOpenInput
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

/-- The preprocessor is a fixed finite table of literal copies and
constants, with a single initial row. It cannot inspect a variable
name or evaluate a clause. -/
inductive Source
  | first | second | third | fixed (a : Lit)
abbrev RowTemplate := Source × Source × Source
structure Layout where
  start : Triple
  empty : List RowTemplate
  one : List RowTemplate
  two : List RowTemplate
  three : List RowTemplate

def decode (a b c : Lit) : Source → Lit
  | .first => a
  | .second => b
  | .third => c
  | .fixed x => x

def Layout.expand (p : Layout) (c : Clause) : List Triple :=
  let run (a b c : Lit) (u : RowTemplate) :=
    (decode a b c u.1,decode a b c u.2.1,decode a b c u.2.2)
  match c with
  | .empty => p.empty.map (run pos pos pos)
  | .one a => p.one.map (run a pos pos)
  | .two a b => p.two.map (run a b pos)
  | .three a b c => p.three.map (run a b c)

def sourceLayout : Layout := {
  start := taut
  empty := [(.fixed pos,.fixed pos,.fixed pos),(.fixed neg,.fixed neg,.fixed neg)]
  one := [(.first,.first,.first)]
  two := [(.first,.second,.second)]
  three := [(.first,.second,.third)] }

theorem template_correct : sourceLayout.expand = triples := by
  funext a
  cases a <;> rfl

def Layout.read (p : Layout) (xs : List Clause) : Σ n, Input n :=
  let ys := xs.flatMap p.expand
  let arr := (p.start :: ys).toArray
  let get := fun i : Cl ys.length => arr[i.val]?.getD p.start
  ⟨ys.length,fun i => (get i).1,fun i => (get i).2.1,fun i => (get i).2.2⟩

theorem feed (xs : List Clause) :
    sourceLayout.read xs = ⟨countRows xs,input xs⟩ := by
  unfold Layout.read
  rw [template_correct]
  rfl

/-- External model interface. PTime is time polynomial in the ordinary
encoding of n and the input record (n indexes n+1 explicit rows).
Independent, non-recursive bounded array comprehensions are allowed.
Neither a user-supplied cost field nor an arbitrary function is an
instruction of this language. -/
structure Model where
  poly : {A B : Shape} → (∀ n, A n → B n) → Prop
  languages : (List Clause → Bool) → Prop
  table : ∀ {A B : Shape} (i : Instr A B), poly (A:=A) (B:=B) i.eval
  reg : ∀ A, poly (A:=A) (B:=A) (fun _ x => x)
  left : ∀ A B, poly (A:=Pair A B) (B:=A) (fun _ x => x.1)
  right : ∀ A B, poly (A:=Pair A B) (B:=B) (fun _ x => x.2)
  comp : ∀ {A B C : Shape} {f : ∀ n, A n → B n} {g : ∀ n, B n → C n},
    poly (A:=A) (B:=B) f → poly (A:=B) (B:=C) g →
    poly (A:=A) (B:=C) (fun n x => g n (f n x))
  pair : ∀ {A B C : Shape} {f : ∀ n, A n → B n} {g : ∀ n, A n → C n},
    poly (A:=A) (B:=B) f → poly (A:=A) (B:=C) g →
    poly (A:=A) (B:=Pair B C) (fun n x => (f n x,g n x))
  join : ∀ {A B : Shape} {f g : ∀ n, A n → List (B n)},
    poly (A:=A) (B:=Vec B) f → poly (A:=A) (B:=Vec B) g →
    poly (A:=A) (B:=Vec B) (fun n x => f n x ++ g n x)
  map : ∀ {A B C : Shape} {f : ∀ n, A n → List (B n)} {g : ∀ n, Pair A B n → C n},
    poly (A:=A) (B:=Vec B) f → poly (A:=Pair A B) (B:=C) g →
    poly (A:=A) (B:=Vec C) (fun n x => (f n x).map (fun y => g n (x,y)))
  flat : ∀ {A B C : Shape} {f : ∀ n, A n → List (B n)} {g : ∀ n, Pair A B n → List (C n)},
    poly (A:=A) (B:=Vec B) f → poly (A:=Pair A B) (B:=Vec C) g →
    poly (A:=A) (B:=Vec C) (fun n x => (f n x).flatMap (fun y => g n (x,y)))
  keep : ∀ {A B : Shape} {f : ∀ n, A n → List (B n)} {g : ∀ n, Pair A B n → Bool},
    poly (A:=A) (B:=Vec B) f → poly (A:=Pair A B) (B:=Bit) g →
    poly (A:=A) (B:=Vec B) (fun n x => (f n x).filter (fun y => g n (x,y)))
  input : ∀ (p : Layout) {f : ∀ n, Input n → Bool},
    poly (A:=Input) (B:=Bit) f → languages (fun xs => f (p.read xs).1 (p.read xs).2)
  compare : poly (A:=Pair Num Num) (B:=Bit) (fun _ z => decide (z.1 < 8*z.2))

theorem Code.poly {A B : Shape} (p : Code A B) (m : Model) :
    m.poly (A:=A) (B:=B) p.eval := by
  induction p with
  | reg => exact m.reg _
  | left => exact m.left _ _
  | right => exact m.right _ _
  | thenDo _ _ f g =>
    have h := m.comp f g
    exact h
  | apply i _ f =>
    have h := m.comp f (m.table i)
    exact h
  | pair _ _ f g => exact m.pair f g
  | join _ _ f g => exact m.join f g
  | map _ _ f g => exact m.map f g
  | flat _ _ f g => exact m.flat f g
  | keep _ _ f g => exact m.keep f g

/-- The direction of Cook-Levin used here. The 2007 Arora-Barak draft,
Theorem 2.10 and Theorem 2.8(3), uses clauses of at most three literals. -/
def CookLevin (m : Model) (collapse : Prop) :=
  ∀ f, m.languages f → (∀ xs, f xs = true ↔ SAT xs) → collapse

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
