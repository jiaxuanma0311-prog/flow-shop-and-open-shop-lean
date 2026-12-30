import T2.RankSup
import T2.OrderCore
namespace FinalT2.Rank
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting Wiring.Threshold Wiring.Threshold.ArrayPlan
set_option maxHeartbeats 720000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7100

variable {D : Class} {M : Native D}


/-- Clamp off-promise input entries to the promise bound. This controls
the storage of the loop even when the input is an arbitrary register. -/
def bound (m : ℕ) := (m^2+1)*m+1
def cost (x : W) : Grid := fun i j => min (cell x i j) (bound x.list.length)
def rows (s : W) := s.fst.list.length
def njobs (s : W) := (row s.fst 0).list.length
def state (s : W) (k : ℕ) : Grid :=
  Order.steps (njobs s) (cost s.fst) (decode s.snd) k
def current (s : W) (k : ℕ) : W :=
  intTable (rows s) (njobs s) (state s k)
def update (s x : W) : W :=
  intTable (rows s) (njobs s)
    (Order.step (njobs s) (cost s.fst) (decode s.snd) (decode x))

theorem number {f : W → W} (hf : M.poly f) : M.poly fun w => W.nat (f w).num :=
  M.add hf (M.const (.nat 0))

theorem fstW {f : W → W} (hf : M.poly f) : M.poly fun w => f w.fst :=
  M.compose (M.left M.identity) hf

theorem fstN {f : W → ℕ} (hf : M.poly fun w => W.nat (f w)) :
    M.poly fun w => W.nat (f w.fst) :=
  M.compose (M.left M.identity) hf

theorem decode_poly {x : W → W} {i j : W → ℕ}
    (hx : M.poly x) (hi : M.poly fun w => W.nat (i w)) (hj : M.poly fun w => W.nat (j w)) :
    M.poly fun w => W.nat (decode (x w) (i w) (j w)) :=
  number (M.left (M.key (row_poly hx hi) hj (M.const .nil)))

theorem branchN {p : W → Prop} [∀ x, Decidable (p x)] {f g : W → ℕ}
    (hp : M.poly fun w => W.bit (decide (p w))) (hf : M.poly fun w => W.nat (f w))
    (hg : M.poly fun w => W.nat (g w)) :
    M.poly fun w => W.nat (if p w then f w else g w) := by
  simpa only [W.ok,decide_eq_true_eq,apply_ite W.nat] using M.branch hp hf hg

theorem cost_poly {x : W → W} {i j : W → ℕ}
    (hx : M.poly x) (hi : M.poly fun w => W.nat (i w)) (hj : M.poly fun w => W.nat (j w)) :
    M.poly fun w => W.nat (cost (x w) (i w) (j w)) := by
  have c := cell_poly hx hi hj
  have t := M.len hx
  have one := M.const (.nat 1)
  have b : M.poly fun w => W.nat (bound (x w).list.length) := by
    simp only [bound,pow_two]
    exact M.add (M.mul (M.add (M.mul t t) one) t) one
  simp only [cost,min_def]
  exact branchN (M.le c b) c b

theorem step_poly {s x : W → W} {i j : W → ℕ}
    (hs : M.poly s) (hx : M.poly x)
    (hi : M.poly fun w => W.nat (i w)) (hj : M.poly fun w => W.nat (j w)) :
    M.poly fun w => W.nat (Order.step (njobs (s w)) (cost (s w).fst)
      (decode (s w).snd) (decode (x w)) (i w) (j w)) := by
  have z := M.const (.nat 0)
  have prev : M.poly fun w => W.nat (i w - 1) := M.sub hi (M.const (.nat 1))
  have vert := branchN (num_eq hi z) z
    (M.add (decode_poly hx prev hj) (cost_poly (M.left hs) prev hj))
  have idx := number (M.right M.identity)
  have low := decode_poly (fstW (M.right hs)) (fstN hi) idx
  have high := decode_poly (fstW (M.right hs)) (fstN hi) (fstN hj)
  have delay := M.add (decode_poly (fstW hx) (fstN hi) idx)
    (cost_poly (fstW (M.left hs)) (fstN hi) idx)
  have dep := branchN (M.lt low high) delay z
  have horiz := sup_poly (f:=fun w l =>
    if decode (s w).snd (i w) l < decode (s w).snd (i w) (j w)
    then decode (x w) (i w) l + cost (s w).fst (i w) l else 0)
    (row_poly (M.left hs) z) dep
  simp only [Order.step,max_def]
  exact branchN (M.le vert horiz) horiz vert

theorem update_poly (M : Native D) : M.poly fun w => update w.fst.fst w.snd := by
  have st := M.left (M.left M.identity)
  have mat := M.left st
  apply intTable_poly (r:=fun w =>
    Order.step (njobs w.fst.fst) (cost w.fst.fst.fst) (decode w.fst.fst.snd) (decode w.snd))
    mat (row_poly mat (M.const (.nat 0)))
  exact step_poly (fstW (fstW st)) (fstW (fstW (M.right M.identity)))
    (number (M.right (M.left M.identity))) (number (M.right M.identity))

#print axioms update_poly
end FinalT2.Rank
