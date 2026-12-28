import GamePolyProfiles
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Extend

def pack (j k d l read yes write : W) :=
  W.pair j (.pair k (.pair d (.pair l (.pair read (.pair yes write)))))
def t (w : W) := w.snd.snd.snd
def dims (w : W) := cross w.fst w.snd.snd.fst
def shift (x : W) := W.nat (x.num+2)
def out (w k : W) := W.nat ((t w).fst.num+1+k.num+1)
def port (w x : W) (b : ℕ) :=
  W.nat ((t w).fst.num+1 + (w.snd.fst.list.length +
    (x.fst.num * (w.snd.snd.fst.list.length*2) + (x.snd.num*2+b))) + 1)
def neg (w x : W) := W.pair (port w x 1) (port w x 0)
def connect (w x : W) :=
  W.pair (shift (Slots.get (Slots.get (t w).snd.fst x.fst) x.snd)) (port w x 1)
def transfer (w k : W) :=
  W.pair (shift (Slots.get (t w).snd.snd.snd k)) (out w k)
def circuit (w g : W) :=
  let b := warp shift g
  let d := dims w
  nets b.fst
    (concat b.snd.fst (seq (d.list.map (neg w))))
    (concat b.snd.snd.fst (concat (seq (w.snd.fst.list.map (transfer w)))
      (seq (d.list.map (connect w)))))
    (concat b.snd.snd.snd.fst (unit (shift (t w).snd.snd.fst)))
    (concat b.snd.snd.snd.snd (unit (.nat 1)))

variable {L : Class} {m : Native L} {a b : W → W}

theorem shift_poly (x : m.poly a) : m.poly (fun w => shift (a w)) := m.add x (m.const (.nat 2))

theorem out_poly (x : m.poly a) (k : m.poly b) : m.poly (fun w => out (a w) (b w)) := by
  have o := m.const (.nat 1)
  have z := m.add (m.add (m.add (m.left (m.right (m.right (m.right x)))) o) k) o
  simp only [W.num] at z
  exact z

theorem port_poly (x : m.poly a) (k : m.poly b) (v : ℕ) :
    m.poly (fun w => port (a w) (b w) v) := by
  have o := m.const (.nat 1)
  have two := m.const (.nat 2)
  have d := m.right (m.right x)
  have y := m.add (m.mul (m.left k) (m.mul (m.len (m.left d)) two))
    (m.add (m.mul (m.right k) two) (m.const (.nat v)))
  have z := m.add (m.add (m.add (m.left (m.right d)) o)
    (m.add (m.len (m.left (m.right x))) y)) o
  simp only [W.num] at z
  exact z

theorem circuit_poly (w : m.poly a) (g : m.poly b) :
    m.poly (fun s => circuit (a s) (b s)) := by
  have x := m.right m.identity
  have y := warp_poly g (shift_poly x)
  have z := m.right y
  have r := m.right z
  have f := m.right r
  have k := m.left (m.right w)
  have d := cross_poly (m.left w) (m.left (m.right (m.right w)))
  have s := m.right (m.right (m.right (m.right w)))
  have v := port_poly (pre w) x 1
  have q := m.map d (m.pair v (port_poly (pre w) x 0))
  have i := m.map d (m.pair (shift_poly (get_poly
    (get_poly (pre (m.left s)) (m.left x)) (m.right x))) v)
  have l := m.map k (m.pair (shift_poly (get_poly (pre (m.right (m.right s))) x))
    (out_poly (pre w) x))
  exact m.pair (m.left y) (m.pair (cat_poly (m.left z) q)
    (m.pair (cat_poly (m.left r) (cat_poly l i))
      (m.pair (cat_poly (m.left f) (unit_poly (shift_poly (m.left (m.right s)))))
        (cat_poly (m.right f) (m.const (unit (.nat 1)))))))

end Extend

end SharpFlow.Advice.Eliminate.GamePoly
