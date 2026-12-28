import GamePolyStepIndex
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Stepper

def span (w : W) := cross (ports w) (field w)
def runs (w : W) := cross (span w) (cross (cols w) (cross (field w) (field w)))

def rise (w t : W) :=
  let j := t.fst.fst
  let k := t.fst.snd
  let i := t.snd.fst
  let v := t.snd.snd
  tri (phase w j k i v.fst) (pin (yes w j i v.snd)) (hit w j k i v.fst v.snd)

def fall (w t z : W) :=
  let j := t.fst.fst
  let k := t.fst.snd
  let i := t.snd.fst
  let v := t.snd.snd
  let a := hit w j k i v.fst v.snd
  tri a (phase w j k (pin i) z) (if z = value w k i v.fst v.snd then a else .nat 0)

def activate (w t : W) := phase w t.fst t.snd (.nat 0) (.nat 0)

def machine (w g : W) :=
  let b := warp pin g
  let r := runs w
  nets (concat b.fst (concat (seq (r.list.map (rise w)))
      (seq ((cross r (field w)).list.map (fun v => fall w v.fst v.snd)))))
    b.snd.fst b.snd.snd.fst
    (concat b.snd.snd.snd.fst (seq ((span w).list.map (activate w))))
    (concat b.snd.snd.snd.snd (unit (.nat 0)))

variable {L : Class} {m : Native L} {x y z : W → W}

theorem span_poly (h : m.poly x) : m.poly (fun c => span (x c)) :=
  cross_poly (m.left h) (m.left (m.right h))

theorem runs_poly (h : m.poly x) : m.poly (fun c => runs (x c)) :=
  cross_poly (span_poly h) (cross_poly (m.left (m.right (m.right h)))
    (cross_poly (m.left (m.right h)) (m.left (m.right h))))

theorem rise_poly (h : m.poly x) (t : m.poly y) : m.poly (fun c => rise (x c) (y c)) := by
  have j := m.left (m.left t)
  have k := m.right (m.left t)
  have i := m.left (m.right t)
  have u := m.right (m.right t)
  exact m.pair (set_poly h j k i (m.left u)) (m.pair (pin_poly (yes_poly h j i (m.right u)))
    (hit_poly h j k i (m.left u) (m.right u)))

theorem fall_poly (ops : CheckOps m) (h : m.poly x) (t : m.poly y) (q : m.poly z) :
    m.poly (fun c => fall (x c) (y c) (z c)) := by
  have j := m.left (m.left t)
  have k := m.right (m.left t)
  have i := m.left (m.right t)
  have u := m.right (m.right t)
  have a := hit_poly h j k i (m.left u) (m.right u)
  have p := m.branch (m.eq q (next_poly ops h k i (m.left u) (m.right u))) a (m.const (.nat 0))
  simp only [W.ok,decide_eq_true_eq] at p
  exact m.pair a (m.pair (set_poly h j k (pin_poly i) q) p)

theorem machine_poly (ops : CheckOps m) (h : m.poly x) (g : m.poly y) :
    m.poly (fun c => machine (x c) (y c)) := by
  have v := m.right m.identity
  have b := warp_poly g (pin_poly v)
  have r := runs_poly h
  have y := m.right (m.right b)
  have z := m.right y
  have lst := m.map (cross_poly r (m.left (m.right h))) (fall_poly ops (pre h) (m.left v) (m.right v))
  have fst := m.map r (rise_poly (pre h) v)
  have on := m.map (span_poly h)
    (set_poly (pre h) (m.left v) (m.right v) (m.const (.nat 0)) (m.const (.nat 0)))
  exact m.pair (cat_poly (m.left b) (cat_poly fst lst)) (m.pair (m.left (m.right b))
    (m.pair (m.left y) (m.pair (cat_poly (m.left z) on)
      (cat_poly (m.right z) (m.const (unit (.nat 0)))))))

end Stepper

end SharpFlow.Advice.Eliminate.GamePoly
