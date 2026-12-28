import GamePolyAlphabet
import GamePolyPolish

namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 320000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots
namespace Emit
open Polish
variable {D : Class} {m : Native D}

def checkWord (p y : W) :=
  many true (.bit true) (nums y.fst.list.length fun i =>
    Polish.compare (ret (.pair p (.nat i))) (ret (get y.fst (.nat i))))

def digit (j y : W) := if j = .nil then y.snd.fst else get y.snd.snd j

def lookup (s p j : W) :=
  many false (.bit false) (seq ((Book.book s).list.map fun y =>
    conj (checkWord p y) (ret (digit j y))))

def witness (s i : W) := lookup s (.pair (get (incident s) (.nat 0)) i) .nil

def outputAt (s e j : W) := lookup s (.pair e s.fst.snd.fst) j

def copy (s p : W) :=
  many true (.bit true) (seq ((Slots.pins s).list.map fun j =>
    Polish.compare (lookup s p j) (outputAt s p.fst j)))

def clause (s t : W) :=
  let a := t.snd
  let i := a.fst
  let j := a.snd.fst
  let k := a.snd.snd
  let w := witness s
  if t.fst = .nat 0 then Polish.compare (w k) (conj (w i) (w j))
  else if t.fst = .nat 1 then Polish.compare (w a.snd) (neg (w i))
  else if t.fst = .nat 2 then Polish.compare (w a.snd) (w i)
  else if t.fst = .nat 3 then Polish.compare (w a) (ret (.bit true))
  else if t.fst = .nat 4 then Polish.compare (w a) (ret (.bit false))
  else Polish.compare (w k) (outputAt s i j)

def active (s r : W) := if r.fst.ok then clause s r.snd else ret (.bit true)

def gates (s : W) :=
  conj (many true (.bit true) (seq ((points s).list.map (copy s))))
    (many true (.bit true) (seq ((flagged s).list.map (active s))))

variable {a b c : W → W}

theorem check_poly (p : m.poly a) (y : m.poly b) :
    m.poly (fun s => checkWord (a s) (b s)) := by
  have j := m.right m.identity
  exact many_poly true (.bit true) (nums_poly (m.left y)
    (compare_poly (ret_poly (m.pair (pre p) j)) (ret_poly (get_poly (pre (m.left y)) j))))

theorem digit_poly (j : m.poly a) (y : m.poly b) : m.poly (fun s => digit (a s) (b s)) := by
  have t := m.branch (m.eq j (m.const .nil)) (m.left (m.right y)) (get_poly (m.right (m.right y)) j)
  simp only [W.ok,decide_eq_true_eq] at t
  exact t

theorem lookup_poly (ops : CheckOps m) (s : m.poly a) (p : m.poly b) (j : m.poly c) :
    m.poly (fun z => lookup (a z) (b z) (c z)) := by
  have y := m.right m.identity
  exact many_poly false (.bit false) (m.map (m.compose s (Book.book_poly ops))
    (conj_poly (check_poly (pre p) y) (ret_poly (digit_poly (pre j) y))))

theorem witness_poly (ops : CheckOps m) (s : m.poly a) (i : m.poly b) :
    m.poly (fun z => witness (a z) (b z)) :=
  lookup_poly ops s (m.pair (get_poly (m.compose s (incident_poly m)) (m.const (.nat 0))) i)
    (m.const .nil)

theorem output_poly (ops : CheckOps m) (s : m.poly a) (e : m.poly b) (j : m.poly c) :
    m.poly (fun z => outputAt (a z) (b z) (c z)) :=
  lookup_poly ops s (m.pair e (m.left (m.right (m.left s)))) j

theorem copy_poly (ops : CheckOps m) (s : m.poly a) (p : m.poly b) :
    m.poly (fun z => copy (a z) (b z)) := by
  have j := m.right m.identity
  have tmp := m.map (m.compose s (pins_poly m))
    (compare_poly (lookup_poly ops (pre s) (pre p) j)
      (output_poly ops (pre s) (pre (m.left p)) j))
  have xx (u v : W) : (W.pair u v).fst = u := rfl
  have yy (u v : W) : (W.pair u v).snd = v := rfl
  simp only [xx,yy] at tmp
  have t := many_poly true (.bit true) tmp
  unfold copy
  exact t

theorem clause_poly (ops : CheckOps m) (s : m.poly a) (t : m.poly b) :
    m.poly (fun z => clause (a z) (b z)) := by
  have v := m.right t
  have i := m.left v
  have j := m.left (m.right v)
  have k := m.right (m.right v)
  have q := m.left t
  have x := witness_poly ops s i
  have y := witness_poly ops s j
  have z := witness_poly ops s k
  have r := witness_poly ops s (m.right v)
  have p := witness_poly ops s v
  exact Slots.ifEq m 0 q (compare_poly z (conj_poly x y))
    (Slots.ifEq m 1 q (compare_poly r (neg_poly x))
      (Slots.ifEq m 2 q (compare_poly r x)
        (Slots.ifEq m 3 q (compare_poly p (m.const (ret (.bit true))))
          (Slots.ifEq m 4 q (compare_poly p (m.const (ret (.bit false))))
            (compare_poly z (output_poly ops s i j))))))

theorem gates_poly (ops : CheckOps m) : m.poly gates := by
  have s := m.left m.identity
  have t := m.right m.identity
  have act : m.poly (fun u => active u.fst u.snd) := m.branch (m.left t) (clause_poly ops s (m.right t)) (m.const (ret (.bit true)))
  have e := conj_poly (many_poly true (.bit true) (m.map (points_poly m) (copy_poly ops s t)))
    (many_poly true (.bit true) (m.map (flagged_poly m) act))
  have xx (u v : W) : (W.pair u v).fst = u := rfl
  have yy (u v : W) : (W.pair u v).snd = v := rfl
  simp only [xx,yy] at e
  exact e
end Emit

end SharpFlow.Advice.Eliminate.GamePoly
