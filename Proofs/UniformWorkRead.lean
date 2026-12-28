import UniformWorkReadStep

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open Closing.Codec Closing.Codec.Reader

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Scanner

variable {D : Class} {m : Native D}
variable {x y z : W → W}

theorem mark_poly (k : ℕ) (hx : m.poly x) : m.poly (fun s => mark k (x s)) :=
  m.pair (m.const (.nat k)) hx

theorem ifEq_poly (k : ℕ) (hx : m.poly x) (hy : m.poly y) (hz : m.poly z) :
    m.poly (fun s => ifEq (x s) k (y s) (z s)) := by
  have h := m.branch (m.eq hx (m.const (.nat k))) hy hz
  simp only [W.ok,decide_eq_true_eq] at h
  exact h

theorem pred_poly (hx : m.poly x) : m.poly (fun s => pred (x s)) :=
  m.sub hx (m.const (.nat 1))

theorem snoc_poly (hx : m.poly x) (hy : m.poly y) :
    m.poly (fun s => snoc (x s) (y s)) :=
  m.cat hx (m.pair hy (m.const .nil))

theorem submit_poly (hp : m.poly x) (hw : m.poly y) :
    m.poly (fun s => submitW (x s) (y s)) := by
  have l := m.left hw
  have a := m.left (m.right hw)
  have b := m.right (m.right hw)
  exact ifEq_poly 0 l
    (ifEq_poly 0 b
      (mark_poly 0 (m.pair (mark_poly 2 (mark_poly 0 (m.pair a hp))) (m.const (.nat 0))))
      (mark_poly 1 (mark_poly 1 (m.pair (m.pair a (pred_poly b)) hp))))
    (ifEq_poly 1 l
      (mark_poly 1 (mark_poly 2 (m.pair a (m.pair b hp))))
      (mark_poly 1 (mark_poly 0 (m.pair
        (snoc_poly (m.left a) (m.pair (m.left b) (m.pair (m.right b) hp))) (m.right a)))))

theorem emit_poly (hx : m.poly x) (hu : m.poly y) :
    m.poly (fun s => emitW (x s) (y s)) := by
  have v := m.right hu
  exact ifEq_poly 0 (m.left hu)
    (mark_poly 0 (m.pair (mark_poly 2 (mark_poly 1 (m.pair v hx))) (m.const (.nat 0))))
    (mark_poly 0 (m.pair (mark_poly 3 (m.pair (m.left v) (m.pair (m.right v) hx)))
      (m.const (.nat 0))))

theorem dispatch_poly (hn : m.poly x) (hu : m.poly y) :
    m.poly (fun s => dispatchW (x s) (y s)) := by
  have l := m.left hu
  have v := m.right hu
  have empty := m.const .nil
  exact ifEq_poly 0 l (mark_poly 1 (mark_poly 0 (m.pair empty hn)))
    (ifEq_poly 1 l (submit_poly (m.branch (m.right v) (mark_poly 2 hn) (mark_poly 1 hn))
      (m.left v))
      (ifEq_poly 2 l (ifEq_poly 0 hn (emit_poly empty v)
        (mark_poly 3 (m.pair v (m.pair (pred_poly hn) empty))))
        (mark_poly 4 (m.pair empty (m.pair (m.left v) (m.pair (m.left (m.right v))
          (m.pair (m.right (m.right v)) hn)))))))

theorem step_poly (m : Native D) : m.poly stepW := by
  have tag := m.left (m.left m.identity)
  have v := m.right (m.left m.identity)
  have b := m.right m.identity
  have a := m.left v
  have r := m.right v
  have tail := snoc_poly (m.right r) b
  exact ifEq_poly 0 tag
    (m.branch b (mark_poly 0 (m.pair a (m.add r (m.const (.nat 1))))) (dispatch_poly r a))
    (ifEq_poly 1 tag (mark_poly 2 (m.pair v b))
      (ifEq_poly 2 tag
        (m.branch r (mark_poly 0 (m.pair (mark_poly 1 (m.pair a b)) (m.const (.nat 0))))
          (submit_poly (mark_poly 0 b) a))
        (ifEq_poly 3 tag
          (ifEq_poly 0 (m.left r)
            (emit_poly tail a)
            (mark_poly 3 (m.pair a (m.pair (pred_poly (m.left r)) tail))))
          (mark_poly 4 (m.pair (snoc_poly a b) r)))))

theorem finish_poly (m : Native D) : m.poly finishW :=
  ifEq_poly 4 (m.left m.identity) (m.right m.identity) (m.const .nil)

theorem full_scan (h : ReaderOps m) :
    m.poly (fun s => state (Reader.scan (s.list.map W.ok)).state) := by
  have t := h.fold stepW (state Reader.initial) 32 (step_poly m) (by
    intro xs
    rw [fold_ok]
    have u : (state Reader.initial).mass ≤ 32 := by
      simp [Reader.initial,state,counter,mark,W.mass]
    exact (scan_mass Reader.initial xs).trans (by omega))
  simp only [fold_ok] at t
  have eq (xs : List Bool) : (Reader.scan xs).state = xs.foldl Reader.next Reader.initial :=
    (Reader.precise Reader.initial #[] xs).1
  simp only [eq]
  exact t

end Scanner

/-- Uniform parser on arbitrary words, including every rejected prefix.
The only loop has one step per input bit. -/
theorem read_run {D : Class} {m : Native D} (h : ReaderOps m)
    {u : W → W} (hu : m.poly u) :
    m.poly (fun s =>
      ((Reader.result (Reader.scan ((u s).list.map W.ok)).state).map
        (fun b => encData b.view)).getD W.nil) := by
  have t := m.compose (m.compose hu (Scanner.full_scan h)) (Scanner.finish_poly m)
  simp only [Scanner.finish_ok] at t
  exact t

#print axioms read_run

end SharpFlow.Advice.Eliminate.UniformWork
