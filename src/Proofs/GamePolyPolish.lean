import GamePolyIndex
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open Build
namespace Polish
variable {A B : Type} {D : Class} {m : Native D}

/-- Preorder. A tagged leaf refers to an input. True denotes a NAND
    using the same wire twice, false a two-operand NAND. -/
def ret (x : W) : W := .pair (.pair .nil x) .nil
def neg (x : W) : W := .pair (.bit true) x
def join (x y : W) : W := .pair (.bit false) (seq (x.list ++ y.list))
def conj (x y : W) := neg (join x y)
def disj (x y : W) := join (neg x) (neg y)
def compare (x y : W) := disj (conj x y) (conj (neg x) (neg y))

def run (d : W → A) : W → List (NAND A) → List (NAND A)
  | .bit true, x::xs => x.neg :: xs
  | .bit false, x::y::xs => x.join y :: xs
  | .pair _ v, xs => .ret (d v) :: xs
  | _, _ => []

def Encodes (d : W → A) (u : W) (g : NAND A) :=
  ∀ s, u.list.foldr (run d) s = g :: s

variable {d : W → A} {x y : W} {p q : NAND A}

theorem ret_ok {v : A} (h : d x = v) : Encodes d (ret x) (.ret v) := by
  subst v
  intro s
  rfl

theorem neg_ok (h : Encodes d x p) : Encodes d (neg x) p.neg := by
  intro s
  change run d (.bit true) (x.list.foldr (run d) s) = _
  rw [h]
  rfl

theorem join_ok (h : Encodes d x p) (k : Encodes d y q) :
    Encodes d (join x y) (p.join q) := by
  intro s
  change run d (.bit false) ((seq (x.list ++ y.list)).list.foldr (run d) s) = _
  rw [list_seq,List.foldr_append,k,h]
  rfl

theorem conj_ok (h : Encodes d x p) (k : Encodes d y q) :
    Encodes d (conj x y) (p.conj q) := neg_ok (join_ok h k)

theorem disj_ok (h : Encodes d x p) (k : Encodes d y q) :
    Encodes d (disj x y) (p.disj q) := join_ok (neg_ok h) (neg_ok k)

theorem compare_ok (h : Encodes d x p) (k : Encodes d y q) :
    Encodes d (compare x y) (NAND.compare p q) :=
  disj_ok (conj_ok h k) (conj_ok (neg_ok h) (neg_ok k))

/-- The leading bytes of p ∧ q and p ∨ q up to the q subprogram.
    Folding a list therefore needs one map and one concatenation. -/
def piece (b : Bool) (x : W) :=
  if b then conj x .nil else disj x .nil

def many (b : Bool) (base : W) (u : W) :=
  seq ((u.list.flatMap (fun x => (piece b x).list)) ++ (ret base).list)

theorem many_ok (b : Bool) {v : A} {base : W} (init : d base = v)
    (l : List B) (f : B → W) (g : B → NAND A) (h : ∀ z, Encodes d (f z) (g z)) :
    Encodes d (many b base (seq (l.map f))) (if b then NAND.meet v g l else NAND.any v g l) := by
  induction l with
  | nil =>
    cases b <;> exact ret_ok init
  | cons z l ih =>
    have a : ∀ x y : W, (piece b x).list ++ y.list =
        (if b then conj x y else disj x y).list := by
      intro x y
      cases b <;> simp [piece,conj,disj,neg,join,W.list]
    intro s
    unfold many
    rw [list_seq,list_seq,List.map_cons,List.flatMap_cons,List.append_assoc]
    have e : ((List.map f l).flatMap (fun x => (piece b x).list) ++ (ret base).list) =
        (many b base (seq (l.map f))).list := by simp only [many,list_seq]
    rw [e,a]
    cases b with
    | true => exact conj_ok (h z) ih s
    | false => exact disj_ok (h z) ih s

variable {f g : W → W}

theorem ret_poly (h : m.poly f) : m.poly (fun s => ret (f s)) :=
  m.pair (m.pair (m.const .nil) h) (m.const .nil)

theorem neg_poly (h : m.poly f) : m.poly (fun s => neg (f s)) :=
  m.pair (m.const (.bit true)) h

theorem join_poly (h : m.poly f) (k : m.poly g) : m.poly (fun s => join (f s) (g s)) :=
  m.pair (m.const (.bit false)) (m.cat h k)

theorem conj_poly (h : m.poly f) (k : m.poly g) : m.poly (fun s => conj (f s) (g s)) :=
  neg_poly (join_poly h k)

theorem disj_poly (h : m.poly f) (k : m.poly g) : m.poly (fun s => disj (f s) (g s)) :=
  join_poly (neg_poly h) (neg_poly k)

theorem compare_poly (h : m.poly f) (k : m.poly g) : m.poly (fun s => compare (f s) (g s)) :=
  disj_poly (conj_poly h k) (conj_poly (neg_poly h) (neg_poly k))

theorem many_poly (b : Bool) (base : W) (h : m.poly f) :
    m.poly (fun s => many b base (f s)) := by
  have a : m.poly (fun s => piece b s.snd) := by
    cases b
    · exact disj_poly (m.right m.identity) (m.const .nil)
    · exact conj_poly (m.right m.identity) (m.const .nil)
  have e := m.cat (m.flatten (m.map h a)) (m.const (ret base))
  simp only [list_seq,List.flatMap_map,W.snd,Function.comp_def] at e
  exact e

end Polish

end SharpFlow.Advice.Eliminate.GamePoly
