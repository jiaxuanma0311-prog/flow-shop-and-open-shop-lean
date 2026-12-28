import GamePolyWeight
import GamePolyBody
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Stepper
variable {L : Class} {m : Native L}

def pkt (p q d l : W) := W.pair p (.pair q (.pair d l))
def ports (s : W) := s.fst
def field (s : W) := s.snd.fst
def cols (s : W) := s.snd.snd.fst
def core (s : W) := s.snd.snd.snd

def phase (w j k i s : W) : W :=
  let q := (field w).list.length
  let v := ((cols w).list.length+1) * q
  .nat ((core w).list.length +
    (j.num * (q*v) + (k.num * v + (i.num*q + s.num))) + 1)

def hit (w j k i s t : W) : W :=
  let q := (field w).list.length
  let d := (cols w).list.length
  let v := d*(q*q)
  .nat ((core w).list.length + ((ports w).list.length*(q*((d+1)*q)) +
    (j.num * (q*v) + (k.num * v + (i.num*(q*q) + (s.num*q + t.num))))) + 1)

def pin (x : W) := W.nat (x.num+1)
def yes (w j i t : W) :=
  let floor := (core w).list.length - ((ports w).list.length*((cols w).list.length*2)+1)
  if t = .nat 1 then W.nat (floor + (j.num*((cols w).list.length*2) + (i.num*2+1)) + 1)
  else if t = .nat 0 then W.nat (floor + (j.num*((cols w).list.length*2) + (i.num*2+0)) + 1)
  else W.nat 1

def value (w k i s t : W) :=
  let q := (field w).list.length
  W.nat ((s.num + t.num * Weights.fold q k.num i.num (cols w).list.length % q) % q)

variable {x y z p u v : W → W}

theorem pin_poly (hx : m.poly x) : m.poly (fun a => pin (x a)) := m.add hx (m.const (.nat 1))

theorem set_poly (h : m.poly x) (j : m.poly y) (k : m.poly z)
    (i : m.poly p) (s : m.poly u) :
    m.poly (fun a => phase (x a) (y a) (z a) (p a) (u a)) := by
  have q := m.len (m.left (m.right h))
  have o := m.const (.nat 1)
  have d := m.right (m.right h)
  have v := m.mul (m.add (m.len (m.left d)) o) q
  have body := m.add (m.mul j (m.mul q v)) (m.add (m.mul k v) (m.add (m.mul i q) s))
  have t := m.add (m.add (m.len (m.right d)) body) o
  simp only [W.num] at t
  exact t

theorem hit_poly (h : m.poly x) (j : m.poly y) (k : m.poly z)
    (i : m.poly p) (s : m.poly u) (t : m.poly v) :
    m.poly (fun a => hit (x a) (y a) (z a) (p a) (u a) (v a)) := by
  have q := m.len (m.left (m.right h))
  have o := m.const (.nat 1)
  have d := m.len (m.left (m.right (m.right h)))
  have a := m.mul d (m.mul q q)
  have b := m.mul (m.len (m.left h)) (m.mul q (m.mul (m.add d o) q))
  have body := m.add (m.mul j (m.mul q a)) (m.add (m.mul k a)
    (m.add (m.mul i (m.mul q q)) (m.add (m.mul s q) t)))
  have f := m.add (m.add (m.len (m.right (m.right (m.right h)))) (m.add b body)) o
  simp only [W.num] at f
  exact f

theorem next_poly (ops : CheckOps m) (h : m.poly x) (k : m.poly z)
    (i : m.poly p) (s : m.poly u) (t : m.poly v) :
    m.poly (fun a => value (x a) (z a) (p a) (u a) (v a)) := by
  have q := m.left (m.right h)
  have d := m.left (m.right (m.right h))
  have r := m.mod (m.add s (m.mod (m.mul t (Weights.fold_poly ops q k i d)) (m.len q))) (m.len q)
  simp only [W.num] at r
  exact r

theorem yes_poly (h : m.poly x) (j : m.poly y)
    (i : m.poly p) (t : m.poly v) :
    m.poly (fun a => yes (x a) (y a) (p a) (v a)) := by
  have o := m.const (.nat 1)
  have z := m.const (.nat 0)
  have two := m.const (.nat 2)
  have r := m.right (m.right h)
  have d := m.mul (m.len (m.left r)) two
  have b := m.sub (m.len (m.right r)) (m.add (m.mul (m.len (m.left h)) d) o)
  have f := m.add (m.add b (m.add (m.mul j d) (m.add (m.mul i two) o))) o
  have g := m.add (m.add b (m.add (m.mul j d) (m.add (m.mul i two) z))) o
  have k := m.branch (m.eq t o) f (m.branch (m.eq t z) g o)
  simp only [W.ok,decide_eq_true_eq,W.num] at k
  exact k

end Stepper

end SharpFlow.Advice.Eliminate.GamePoly
