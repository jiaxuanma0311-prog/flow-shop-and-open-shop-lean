import GamePolyNext
import GamePolyRank
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Slots Build Incidence
namespace Next
variable {L : Class} {m : Native L}

def plus (a b : W) := ids (a.list.length + b.list.length)
def times (a b : W) := ids (a.list.length * b.list.length)
def inc (a : W) := ids (a.list.length+1)
def expo (a : W) (k : ℕ) := ids (a.list.length^k)
def column (a : W) := ids (a.list.length.log2 + 1)

variable {f g : W → W}

theorem plus_poly (a : m.poly f) (b : m.poly g) :
    m.poly (fun s => plus (f s) (g s)) := by
  have h := ids_poly (m.cat a b)
  simp only [list_seq,List.length_append] at h
  exact h

theorem times_poly (a : m.poly f) (b : m.poly g) :
    m.poly (fun s => times (f s) (g s)) := by
  have h := ids_poly (cross_poly a b)
  have q (x y : W) : (cross x y).list.length = x.list.length*y.list.length := by
    unfold cross
    rw [list_seq]
    induction x.list with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp only [q] at h
  exact h

theorem inc_poly (a : m.poly f) : m.poly (fun s => inc (f s)) := by
  have h := m.tabs a 1 1
  simp only [one_mul] at h
  exact h

theorem expo_poly (h : CheckOps m) (a : m.poly f) (k : ℕ) :
    m.poly (fun s => expo (f s) k) :=
  check_range h a (n:=fun s => (f s).list.length^k) (Scale.fixed_pow (m.len a) k)
    (CheckWork.Small.par.pow k)
    (fun s => Nat.pow_le_pow_left ((f s).len_bound.trans (Nat.le_add_right _ _)) _)

theorem column_poly (h : CheckOps m) (a : m.poly f) :
    m.poly (fun s => column (f s)) :=
  check_range h a (n:=fun s => (f s).list.length.log2+1) (m.add (check_log h a) (m.const (.nat 1)))
    CheckWork.Small.par
    (fun s => Nat.add_le_add ((Nat.log2_le_self _).trans (f s).len_bound) (by decide))

def proofCols (a A : ℕ) (w : W) := column (expo (expo (expo w.fst 8) (30*a)) A)
def oldPins (w : W) := Slots.pins w.snd
def inserted (w : W) := (dimensions w.snd).snd.fst
def privateW (w : W) :=
  let l := (dimensions w.snd).snd.snd.snd
  let sy := times w.snd.fst.fst.snd.snd.snd.fst (ids 2)
  let c := column sy
  plus l (plus (inc (inc (oldPins w))) (plus c (times sy (inc c))))

def layoutW (a A : ℕ) (w : W) :=
  let d := proofCols a A w
  let p := plus (privateW w) (times (inserted w) (plus d (inc d)))
  inc (plus (inc p) (plus (oldPins w) (times (inserted w) (times d (ids 2)))))

def cellW (a A : ℕ) (w : W) :=
  let q := fieldIds w
  let j := inserted w
  let d := proofCols a A w
  inc (plus (layoutW a A w) (plus (times j (times q (times (inc d) q)))
    (times j (times q (times d (times q q))))))

def tapeW (a A : ℕ) (w : W) :=
  inc (plus (oldPins w) (times (expo (expo w.fst 8) 24) (cellW a A w)))

theorem oldPins_poly (m : Native L) : m.poly oldPins := by
  have h := m.compose (m.right m.identity) (pins_poly m)
  exact h
theorem inserted_poly (m : Native L) : m.poly inserted :=
  m.left (m.right (m.compose (m.right m.identity) (dimensions_poly m)))

theorem cols_poly (ops : CheckOps m) (a A : ℕ) : m.poly (proofCols a A) :=
  column_poly ops (expo_poly ops (expo_poly ops (expo_poly ops (m.left m.identity) 8) (30*a)) A)

theorem private_poly (ops : CheckOps m) : m.poly privateW := by
  have l := m.right (m.right (m.right (m.compose (m.right m.identity) (dimensions_poly m))))
  have y := m.left (m.left (m.right m.identity))
  have sy := times_poly (m.left (m.right (m.right (m.right y)))) (m.const (ids 2))
  have c := column_poly ops sy
  exact plus_poly l (plus_poly (inc_poly (inc_poly (oldPins_poly m)))
    (plus_poly c (times_poly sy (inc_poly c))))

theorem layout_poly (ops : CheckOps m) (a A : ℕ) : m.poly (layoutW a A) := by
  have d := cols_poly ops a A
  have j := inserted_poly m
  have p := plus_poly (private_poly ops) (times_poly j (plus_poly d (inc_poly d)))
  exact inc_poly (plus_poly (inc_poly p) (plus_poly (oldPins_poly m)
    (times_poly j (times_poly d (m.const (ids 2))))))

theorem cell_poly (ops : CheckOps m) (a A : ℕ) : m.poly (cellW a A) := by
  have d := cols_poly ops a A
  have j := inserted_poly m
  have q := field_poly ops
  exact inc_poly (plus_poly (layout_poly ops a A)
    (plus_poly (times_poly j (times_poly q (times_poly (inc_poly d) q)))
      (times_poly j (times_poly q (times_poly d (times_poly q q))))))

theorem tapeW_poly (ops : CheckOps m) (a A : ℕ) : m.poly (tapeW a A) :=
  inc_poly (plus_poly (oldPins_poly m)
    (times_poly (expo_poly ops (expo_poly ops (m.left m.identity) 8) 24) (cell_poly ops a A)))

end Next

end SharpFlow.Advice.Eliminate.GamePoly
