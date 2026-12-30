import GamePolyRecodeProof
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace GuardStep
variable {L : Class} {m : Native L}


def config (l : ℕ) (R cap g : W) := W.pair (.nat l) (.pair R (.pair cap g))
def links (s : W) := s.snd.fst
def cap (s : W) := s.snd.snd.fst
def saved (s : W) := s.snd.snd.snd
def rows (s : W) := ids (links s).list.length
def cols (s : W) := ids (cap s).list.length

def addr0 (s j : W) := j.num * ((cap s).list.length + ((cap s).list.length+1))
def back (s j i : W) := W.nat (s.fst.num + (addr0 s j + i.num))
def pos (s j i : W) := W.nat (s.fst.num + (addr0 s j + ((cap s).list.length+i.num)))
def source (s j i : W) := Slots.get (Slots.get (links s) j) i
def choice (s j i : W) :=
  if (Slots.get (cap s) i).ok then source s j i else back s j i
def tests (s : W) := roll (rows s) fun j => roll (cols s) fun i =>
    unit (tri (pos s j i) (choice s j i) (pos s j (.nat (i.num+1))))
def flips (s : W) := roll (rows s) fun j => roll (cols s) fun i =>
    unit (.pair (source s j i) (back s j i))
def keep (s : W) := roll (rows s) fun j => roll (cols s) fun i =>
    if (Slots.get (cap s) i).ok then .nil else
      unit (.pair (pos s j i) (pos s j (.nat (i.num+1))))
def starts (s : W) := roll (rows s) fun j => unit (pos s j (.nat 0))

def augment (s : W) :=
  nets (concat (band (saved s)) (tests s))
    (concat (inv (saved s)) (flips s)) (concat (copy (saved s)) (keep s))
    (concat (one (saved s)) (starts s)) (zero (saved s))

variable {a b c : W → W}
theorem links_poly (h : m.poly a) : m.poly (fun x => links (a x)) := m.left (m.right h)
theorem cap_poly (h : m.poly a) : m.poly (fun x => cap (a x)) :=
  m.left (m.right (m.right h))
theorem rows_poly (h : m.poly a) : m.poly (fun x => rows (a x)) := ids_poly (links_poly h)
theorem cols_poly (h : m.poly a) : m.poly (fun x => cols (a x)) := ids_poly (cap_poly h)

theorem addr_poly (s : m.poly a) (j : m.poly b) :
    m.poly (fun x => W.nat (addr0 (a x) (b x))) := by
  have v := m.len (cap_poly s)
  exact m.mul j (m.add v (m.add v (m.const (.nat 1))))

theorem back_poly (s : m.poly a) (j : m.poly b) (i : m.poly c) :
    m.poly (fun x => back (a x) (b x) (c x)) :=
  m.add (m.left s) (m.add (addr_poly s j) i)

theorem pos_poly (s : m.poly a) (j : m.poly b) (i : m.poly c) :
    m.poly (fun x => pos (a x) (b x) (c x)) :=
  m.add (m.left s) (m.add (addr_poly s j) (m.add (m.len (cap_poly s)) i))

theorem source_poly (s : m.poly a) (j : m.poly b) (i : m.poly c) :
    m.poly (fun x => source (a x) (b x) (c x)) :=
  get_poly (get_poly (links_poly s) j) i

theorem choice_poly (s : m.poly a) (j : m.poly b) (i : m.poly c) :
    m.poly (fun x => choice (a x) (b x) (c x)) :=
  m.branch (get_poly (cap_poly s) i) (source_poly s j i) (back_poly s j i)

theorem augment_poly (m : Native L) : m.poly augment := by
  have l := m.left m.identity
  have r := m.right m.identity
  have j := pre r
  have s := pre l
  have nxt := pos_poly s j (m.add r (m.const (.nat 1)))
  have cmp : m.poly tests :=
    roll_poly (rows_poly m.identity) (roll_poly (cols_poly l)
      (unit_poly (m.pair (pos_poly s j r) (m.pair (choice_poly s j r) nxt))))
  have flip : m.poly flips :=
    roll_poly (rows_poly m.identity) (roll_poly (cols_poly l)
      (unit_poly (m.pair (source_poly s j r) (back_poly s j r))))
  have zeroes : m.poly keep :=
    roll_poly (rows_poly m.identity) (roll_poly (cols_poly l)
      (m.branch (get_poly (cap_poly s) r) (m.const .nil)
        (unit_poly (m.pair (pos_poly s j r) nxt))))
  have start : m.poly starts :=
    roll_poly (rows_poly m.identity) (unit_poly (pos_poly l r (m.const (.nat 0))))
  have g : m.poly saved := m.right (m.right r)
  have b := m.right g
  have c := m.right b
  have d := m.right c
  exact m.pair (cat_poly (m.left g) cmp)
    (m.pair (cat_poly (m.left b) flip) (m.pair (cat_poly (m.left c) zeroes)
      (m.pair (cat_poly (m.left d) start) (m.right d))))

end GuardStep
end SharpFlow.Advice.Eliminate.GamePoly

