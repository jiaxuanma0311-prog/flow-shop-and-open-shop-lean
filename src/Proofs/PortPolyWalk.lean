import PortPolyTable
import PathPolyWalk
import MatrixWorkIndex
import UniformWorkSlice

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers MatrixWork PathPoly
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {H : Provider}
variable {α : Type} {n t : ℕ}

def turns (z : Fin t → MatrixWork.Port) : W :=
  seq (List.ofFn fun i => W.nat (z i).val)

theorem step_succ (f : α → MatrixWork.Port → α) (x : α) (z : Fin t → MatrixWork.Port) (i : ℕ) (hi : i < t) :
    stepAt f t x z (i+1) = f (stepAt f t x z i) (z ⟨i,hi⟩) := by
  induction t generalizing x i with
  | zero => omega
  | succ t ih =>
    cases i with
    | zero => simp only [stepAt]; rfl
    | succ i =>
      rw [stepAt,stepAt]
      exact ih _ (fun j => z j.succ) i (by omega)

def walkAt (a b : W) (x i : ℕ) :=
  W.pair a (.pair b (.pair (.nat x) (seq (b.list.take i))))

theorem walk_step (H : Provider) (z : Fin t → MatrixWork.Port) (k i x : ℕ) (hk : k < t)
    (y : Fin n) :
    PathPoly.move (walkAt (tab H n (2^13)) (turns z) x i) k y.val =
      (SharpFlow.Tests.Ports.Numbered.read (compile H n (2^13)).1 y (z ⟨k,hk⟩)).val := by
  simp only [PathPoly.move,walkAt,W.fst,W.snd,turns,entry,rel,key,list_seq,
    List.getElem?_ofFn, dif_pos hk,Option.getD_some,W.num,Fin.isLt,dif_pos]

theorem trace_eq (H : Provider) (e : α ≃ Fin n) (x : α) (z : Fin t → MatrixWork.Port)
    (i : ℕ) (hi : i ≤ t) :
    foldWalk (walkAt (tab H n (2^13)) (turns z) (e x).val i) =
      W.nat (e (stepAt (walk H e (2^13)) t x z i)).val := by
  let a := walkAt (tab H n (2^13)) (turns z) (e x).val i
  have eq (k : ℕ) (hk : k ≤ t) :
      trajectory a k = (e (stepAt (walk H e (2^13)) t x z k)).val := by
    induction k with
    | zero => rw [stepAt]; rfl
    | succ k ih =>
      rw [trajectory,ih (by omega),step_succ _ _ _ k hk,walk_step H z k _ _ hk]
      simp only [walk,SharpFlow.Tests.Ports.Numbered.move,Equiv.apply_symm_apply]
  have len : a.snd.snd.snd.list.length = i := by
    simp [a,walkAt,W.snd,turns,min_eq_left hi]
  change W.nat (trajectory a a.snd.snd.snd.list.length) = _
  rw [len,eq i hi]

def look (dictionary : W) (x : W) (z : W) (i : ℕ) (ports : W) :=
  rel dictionary (foldWalk (walkAt ports z (dictionary.list.idxOf x) i)).num

theorem look_poly (ops : CheckOps m) {dict x z k a : W → W} (hd : m.poly dict)
    (hx : m.poly x) (hz : m.poly z) (hk : m.poly k) (ha : m.poly a) :
    m.poly (fun s => look (dict s) (x s) (z s) (k s).num (a s)) :=
  m.key hd (m.compose (m.pair ha (m.pair hz (m.pair (m.pos hx hd)
    (slice_take hz hk)))) (poly_walk ops)) (m.const .nil)

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
