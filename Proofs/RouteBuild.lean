import RouteCodes
import Mathlib.Data.Fintype.Sigma
import RouteAffine

namespace SharpFlow.Tests
open Finset FlowShop FlowShop.Game
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640
variable {E X Y H S I J T Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [AddCommGroup T] [Fintype Ω] [Nonempty Ω] [Fintype T] [Fintype Z] [Nonempty Z]
  [Fintype U] [Nonempty U]
  (R : ∀ u e, T →+ space G B u e)
  (inner : T × Ω → Z → T × Ω)
  (outer : ∀ y, Base G B y × Paths (T × Ω) Z t → U →
    Base G B y × Paths (T × Ω) Z t)

/-- Jobs retain all walk multiplicities, including coincident walks
    having distinct ports. -/
abbrev Job (T Ω Z U : Type) := Σ y : Y, Seed (ZMod (t+1)) J ×
  Paths (Base G B y × Paths (T × Ω) Z t) U t

omit [DecidableEq Y] [Fintype E] [Fintype X] [Fintype Y] in
include G in
theorem an_edge : Nonempty X := ⟨G.left (Classical.arbitrary E)⟩

def label (x : X) := (Fintype.equivFin X x).val

theorem label_inj : Function.Injective (label (X:=X)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

def vertex (i : ℕ) : X :=
  letI : Nonempty X := an_edge G
  Function.invFun label i

omit [DecidableEq Y] [Fintype E] [Fintype Y] in
theorem vertex_label (x : X) : vertex G (label x) = x := by
  letI : Nonempty X := an_edge G
  exact Function.leftInverse_invFun label_inj x

def outerLetter (j : Job G B T Ω Z U) (i : ℕ) :=
  Inner.letter (outer j.1) t j.2.2.1 j.2.2.2 i

def edge (j : Job G B T Ω Z U) (i : ℕ) := (outerLetter G B outer j i).1.1.val

def base (j : Job G B T Ω Z U) (i : ℕ) := (outerLetter G B outer j i).1.2

def input (j : Job G B T Ω Z U) (i k : ℕ) : T × Ω :=
  let c := (outerLetter G B outer j i).2
  Inner.letter inner t c.1 c.2 k

def row (z : Start G B) : Row (ZMod (t+1)) (Slot B.o)
  | none => z.1
  | some x => z.2 x

def delta (j : Job G B T Ω Z U) (i k : ℕ) :=
  (R j.2.1 (edge G B outer j i) (input G B inner outer j i k).1).val

def first (T Ω Z U : Type) [Zero T] [Nonempty Ω] [Nonempty Z] [Nonempty U]
    (x : ZMod (t+1)) : Job G B T Ω Z U :=
  let e := Classical.arbitrary E
  ⟨G.right e,0,
    ((⟨e,rfl⟩,(x,0)),((0,Classical.arbitrary Ω),fun _ => Classical.arbitrary Z)),
    fun _ => Classical.arbitrary U⟩

def index (i : ℕ) : Job G B T Ω Z U :=
  letI : Nonempty (Job G B T Ω Z U) := ⟨first G B T Ω Z U 0⟩
  Function.invFun label i

omit [Fintype X] in
theorem index_label (j : Job G B T Ω Z U) :
    index G B (label j) = j := by
  letI : Nonempty (Job G B T Ω Z U) := ⟨first G B T Ω Z U 0⟩
  exact Function.leftInverse_invFun label_inj j

def table : Affine (Fintype.card (Job G B T Ω Z U)) (t+1) B.o J where
  hn := by
    have hinj : Function.Injective (first G B T Ω Z U) := by
      intro x y eq
      exact congrArg (fun j : Job G B T Ω Z U => j.2.2.1.1.2.1) eq
    have sub := Fintype.card_le_of_injective _ hinj
    rw [ZMod.card] at sub
    exact (Fact.out : (t+1).Prime).two_le.trans sub
  B := Fintype.card X
  C := fun x => B.C (vertex G x)
  left := fun j i => label (G.left (edge G B outer (index G B j) i))
  left_lt := fun _ _ => Fin.isLt _
  idx := fun j i => B.idx (edge G B outer (index G B j) i)
  test := fun j => (index G B (T:=T) (Ω:=Ω) (Z:=Z) (U:=U) j).2.1
  start := fun j i => row G B (base G B outer (index G B j) i)
  R := fun j => delta G B R inner outer (index G B j)
  rows := by
    intro j i k _ _ _
    rw [vertex_label]
    exact (R _ _ _).property
  varies := by
    refine ⟨0,?_⟩
    intro x
    let j := first G B T Ω Z U x
    refine ⟨label j,Fin.isLt (Fintype.equivFin _ j),?_⟩
    rw [index_label G B j]
    simp [j,first,row,base,outerLetter,delta,input,Inner.letter]

structure Family (P : ℕ) (Ω : Type) where
  size : ℕ
  pos : 0 < size
  path : ∀ e, Ω → Fin (Window.lengthAt P e) → ℕ
  bounded : ∀ e, e < P → ∀ w j, path e w j < size
  inc : ∀ e, e < P → ∀ w, StrictMono (path e w)

def Family.point {P : ℕ} (f : Family P Ω) (e : ℕ) (w : Ω) (j : ℕ) :=
  if h : j < Window.lengthAt P e then f.path e w ⟨j,h⟩ else 0



def paths (f : Family (t+1) Ω) : (table G B R inner outer).Paths where
  size := f.size
  pos := fun j i k =>
    f.point ((table G B R inner outer).exponent j i k)
      (input G B inner outer (index G B j) i k).2
  bound := by
    intro j i k h
    unfold Family.point
    split
    · exact f.bounded _ (ZMod.val_lt _) _ _
    · exact f.pos
  inc := by
    intro j i k r s h hs
    unfold Family.point
    change s < Window.lengthAt (t+1) ((table G B R inner outer).exponent j i k) at hs
    rw [dif_pos hs,dif_pos (h.trans hs)]
    exact f.inc _ (ZMod.val_lt _) _ h

variable (f : Family (t+1) Ω)
def selected := (table G B R inner outer).choices (paths G B R inner outer f)

def lineNo (i : ℕ) (x : X) (k : ℕ) (z : Slot B.o → ZMod (t+1)) :=
  let b := Fintype.card X + Fintype.card (Slot B.o → ZMod (t+1))
  ((i*b+label x)*(t+1)+k)*b+Affine.tag z

theorem represented (y : Y) (u : Seed (ZMod (t+1)) J) :
    (selected G B R inner outer f).represents inner (outer y) f.path
      (code G B (lineNo G B) R y u) := by
  intro p
  let j : Job G B T Ω Z U := ⟨y,u,p⟩
  refine ⟨label j,Fin.isLt (Fintype.equivFin _ j),?_⟩
  intro i hi k hk
  let b := Inner.letter (outer y) t p.1 p.2 i
  let c := code G B (lineNo G B) R y u i b.1 k (Inner.letter inner t b.2.1 b.2.2 k)
  let g := table G B R inner outer
  have z : g.sample (label j) i k = row G B (b.1.2 + Slice.move (space G B u b.1.1.val)
      (R u b.1.1.val (Inner.letter inner t b.2.1 b.2.2 k).1)) := by
    funext x
    simp only [g,Affine.sample,table,index_label G B j]
    cases x <;> rfl
  have e : g.exponent (label j) i k = c.2.1 := by
    rw [Affine.exponent,z]
    rfl
  refine ⟨?_,e,?_⟩
  · change ((i*g.width+g.left (label j) i)*(t+1)+k)*g.width+g.shift (label j) i k = c.1
    unfold Affine.shift
    rw [z]
    have l : g.left (label j) i = label (G.left b.1.1.val) := by
      simp only [g,table,index_label G B j]
      rfl
    rw [l]
    rfl
  · intro r
    change f.point (g.exponent (label j) i k) (input G B inner outer (index G B (label j)) i k).2
      r.val = f.path c.2.1 c.2.2 r
    rw [e,index_label G B j,Family.point,dif_pos r.isLt]
    rfl

end
end SharpFlow.Tests

