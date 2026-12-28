import GamePolyRecodeRaw
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace RecodeStep
variable {L : Class} {m : Native L}


/-- l raw wires, each old output pin, one row per alphabet symbol,
    the output pin identifiers (including the extra pin), the old mask. -/
def config (l : ℕ) (w y k g : W) := W.pair (.nat l) (.pair w (.pair y (.pair k g)))
def writes (s : W) := s.snd.fst
def symbols (s : W) := s.snd.snd.fst
def keys (s : W) := s.snd.snd.snd.fst
def saved (s : W) := s.snd.snd.snd.snd
def base (s : W) := s.fst
def cols (s : W) := ids (writes s).list.length
def letters (s : W) := ids (symbols s).list.length

def ans (s j : W) := W.nat ((base s).num + (j.num+1))
def neg (s i : W) := W.nat ((base s).num + ((keys s).list.length+1 + i.num))
def equ (s y i : W) := W.nat ((base s).num + ((keys s).list.length+1 +
    ((writes s).list.length + (y.num*((writes s).list.length+1) + i.num))))
def lastEq (s y : W) := equ s y (.nat (writes s).list.length)
def choose (s y i : W) :=
  if (Slots.get (Slots.get (symbols s) y).fst i).ok then Slots.get (writes s) i else neg s i
def finish (s y j : W) :=
  if (Slots.get (Slots.get (symbols s) y).snd j).ok then lastEq s y else base s

def tests (s : W) := roll (letters s) fun y => roll (cols s) fun i =>
    unit (tri (equ s y i) (choose s y i) (equ s y (.nat (i.num+1))))
def outputs (s : W) := roll (letters s) fun y => roll (keys s) fun j =>
    unit (tri (lastEq s y) (ans s j) (finish s y j))
def flips (s : W) := roll (cols s) fun i =>
    unit (.pair (Slots.get (writes s) i) (neg s i))
def starts (s : W) := roll (letters s) fun y => unit (equ s y (.nat 0))

def augment (s : W) :=
  nets (concat (band (saved s)) (concat (tests s) (outputs s)))
    (concat (inv (saved s)) (flips s)) (copy (saved s))
    (concat (one (saved s)) (starts s)) (concat (zero (saved s)) (unit (base s)))

variable {a b c : W → W}

theorem writes_poly (h : m.poly a) : m.poly (fun x => writes (a x)) := m.left (m.right h)
theorem symbols_poly (h : m.poly a) : m.poly (fun x => symbols (a x)) :=
  m.left (m.right (m.right h))
theorem keys_poly (h : m.poly a) : m.poly (fun x => keys (a x)) :=
  m.left (m.right (m.right (m.right h)))
theorem cols_poly (h : m.poly a) : m.poly (fun x => cols (a x)) := ids_poly (writes_poly h)
theorem letters_poly (h : m.poly a) : m.poly (fun x => letters (a x)) := ids_poly (symbols_poly h)

theorem ans_poly (s : m.poly a) (j : m.poly b) :
    m.poly (fun x => ans (a x) (b x)) :=
  m.add (m.left s) (m.add j (m.const (.nat 1)))

theorem neg_poly (s : m.poly a) (i : m.poly b) :
    m.poly (fun x => neg (a x) (b x)) :=
  m.add (m.left s) (m.add (m.add (m.len (keys_poly s)) (m.const (.nat 1))) i)

theorem equ_poly (s : m.poly a) (y : m.poly b) (i : m.poly c) :
    m.poly (fun x => equ (a x) (b x) (c x)) := by
  have u := m.len (writes_poly s)
  have h := m.const (.nat 1)
  exact m.add (m.left s) (m.add (m.add (m.len (keys_poly s)) h)
    (m.add u (m.add (m.mul y (m.add u h)) i)))

theorem last_poly (s : m.poly a) (y : m.poly b) :
    m.poly (fun x => lastEq (a x) (b x)) :=
  equ_poly s y (m.len (writes_poly s))

theorem choose_poly (s : m.poly a) (y : m.poly b) (i : m.poly c) :
    m.poly (fun x => choose (a x) (b x) (c x)) :=
  m.branch (get_poly (m.left (get_poly (symbols_poly s) y)) i)
    (get_poly (writes_poly s) i) (neg_poly s i)

theorem finish_poly (s : m.poly a) (y : m.poly b) (i : m.poly c) :
    m.poly (fun x => finish (a x) (b x) (c x)) :=
  m.branch (get_poly (m.right (get_poly (symbols_poly s) y)) i)
    (last_poly s y) (m.left s)

theorem augment_poly (m : Native L) : m.poly augment := by
  have l := m.left m.identity
  have r := m.right m.identity
  have y := pre r
  have s := pre l
  have cmp : m.poly tests :=
    roll_poly (letters_poly m.identity) (roll_poly (cols_poly l)
      (unit_poly (m.pair (equ_poly s y r) (m.pair (choose_poly s y r)
        (equ_poly s y (m.add r (m.const (.nat 1))))))))
  have out : m.poly outputs :=
    roll_poly (letters_poly m.identity) (roll_poly (keys_poly l)
      (unit_poly (m.pair (last_poly s y) (m.pair (ans_poly s r) (finish_poly s y r)))))
  have flip : m.poly flips :=
    roll_poly (cols_poly m.identity)
      (unit_poly (m.pair (get_poly (writes_poly l) r) (neg_poly l r)))
  have start : m.poly starts :=
    roll_poly (letters_poly m.identity) (unit_poly (equ_poly l r (m.const (.nat 0))))
  have g : m.poly saved := m.right (m.right (m.right r))
  have b := m.right g
  have c := m.right b
  have d := m.right c
  exact m.pair (cat_poly (m.left g) (cat_poly cmp out))
    (m.pair (cat_poly (m.left b) flip) (m.pair (m.left c)
      (m.pair (cat_poly (m.left d) start) (cat_poly (m.right d) (unit_poly l)))))

end RecodeStep
end SharpFlow.Advice.Eliminate.GamePoly

