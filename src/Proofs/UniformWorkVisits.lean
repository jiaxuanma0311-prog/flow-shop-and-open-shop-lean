import CurrentCostOpenNative
import RouteRanking

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000

/-- Store one explicit path at each (job, layer, inner) position. The
fourth list has the actual path length, with no padding to 4^P. -/
def encChoices {n P : ℕ} (a : Choices n P) : W :=
  .pair (.nat a.B) (.pair (.nat a.J) (seq ((List.range n).map fun j =>
    seq ((List.range P).map fun i =>
      seq ((List.range P).map fun k =>
        W.pair (.nat (a.left j i)) (.pair (.nat (a.shift j i k))
          (.pair (.nat (a.exp j i k)) (seq ((List.range (4^(P-a.exp j i k))).map
            fun t => W.nat (a.path j i k t))))))))))

namespace VisitScan
variable {D : Class} {m : Native D}

/-- All loop bounds come from present lists, even on malformed records. -/
def indexed (w : W) (f : ℕ → W → List W) : List W :=
  (List.range w.list.length).flatMap fun j => f j (w.list[j]?.getD .nil)

theorem indexed_seq (n : ℕ) (g : ℕ → W) (f : ℕ → W → List W) :
    indexed (seq ((List.range n).map g)) f = (List.range n).flatMap (fun j => f j (g j)) := by
  simp only [indexed,list_seq,List.length_map,List.length_range]
  apply List.flatMap_congr
  intro j hj
  have lt := List.mem_range.mp hj
  have len : j < ((List.range n).map g).length := by simpa using lt
  rw [List.getElem?_eq_getElem len,Option.getD_some,List.getElem_map,List.getElem_range]

theorem indexed_poly {x : W → W} (hx : m.poly x) (f : W → ℕ → W → List W)
    (hf : m.poly (fun t => seq (f t.fst.fst t.fst.snd.num t.snd))) :
    m.poly (fun s => seq (indexed (x s) (f s))) := by
  have atIndex := m.key (m.compose (m.left m.identity) hx) (m.right m.identity) (m.const .nil)
  have body := m.compose (m.pair m.identity atIndex) hf
  have all := m.flatten (m.map (m.tabs hx 1 0) body)
  simp only [list_seq,Nat.one_mul,Nat.add_zero,List.flatMap_map,Function.comp_def,W.fst,
    W.snd,W.num] at all
  exact all

def entry (B J n P j i k : ℕ) (c t : W) : W :=
  let line := ((i*B + c.fst.num)*P+k)*B+c.snd.fst.num
  let e := c.snd.snd.fst.num
  .pair (.nat (((line*J+t.num)*P+e)*n+j)) (.pair (.nat j) (.nat e))

def path (B J n P j i k : ℕ) (c : W) : List W :=
  c.snd.snd.snd.list.map (entry B J n P j i k c)

def layer (B J n P j i : ℕ) (row : W) : List W :=
  indexed row (path B J n P j i)

def job (B J n j : ℕ) (rows : W) : List W :=
  indexed rows (layer B J n rows.list.length j)

def emit (w : W) : W :=
  let a := w.snd.snd
  let n := a.list.length
  .pair (.nat n) (seq (indexed a (job w.fst.num w.snd.fst.num n)))

theorem entry_poly {B J n P j i k : W → ℕ} {c t : W → W}
    (b : m.poly (fun s => W.nat (B s))) (d : m.poly (fun s => W.nat (J s)))
    (u : m.poly (fun s => W.nat (n s))) (v : m.poly (fun s => W.nat (P s)))
    (r : m.poly (fun s => W.nat (j s))) (l : m.poly (fun s => W.nat (i s)))
    (z : m.poly (fun s => W.nat (k s))) (a : m.poly c) (p : m.poly t) :
    m.poly (fun s => entry (B s) (J s) (n s) (P s) (j s) (i s) (k s) (c s) (t s)) := by
  have first := m.add (m.mul l b) (m.left a)
  have line := m.add (m.mul (m.add (m.mul first v) z) b) (m.left (m.right a))
  have e := m.add (m.left (m.right (m.right a))) (m.const (.nat 0))
  have slot := m.add (m.mul line d) p
  have key := m.add (m.mul (m.add (m.mul slot v) e) u) r
  exact m.pair key (m.pair r e)

theorem number {x : W → W} (hx : m.poly x) :
    m.poly (fun s => W.nat (x s).num) :=
  m.add hx (m.const (.nat 0))

theorem path_poly {B J n P j i k : W → ℕ} {c : W → W}
    (b : m.poly (fun s => W.nat (B s))) (d : m.poly (fun s => W.nat (J s)))
    (u : m.poly (fun s => W.nat (n s))) (v : m.poly (fun s => W.nat (P s)))
    (r : m.poly (fun s => W.nat (j s))) (l : m.poly (fun s => W.nat (i s)))
    (z : m.poly (fun s => W.nat (k s))) (a : m.poly c) :
    m.poly (fun s => seq (path (B s) (J s) (n s) (P s) (j s) (i s) (k s) (c s))) := by
  have prev := m.left m.identity
  have out := entry_poly (m.compose prev b) (m.compose prev d)
    (m.compose prev u) (m.compose prev v) (m.compose prev r) (m.compose prev l)
    (m.compose prev z) (m.compose prev a) (m.right m.identity)
  exact m.map (m.right (m.right (m.right a))) out

theorem layer_poly {B J n P j i : W → ℕ} {x : W → W}
    (b : m.poly (fun s => W.nat (B s))) (d : m.poly (fun s => W.nat (J s)))
    (u : m.poly (fun s => W.nat (n s))) (v : m.poly (fun s => W.nat (P s)))
    (r : m.poly (fun s => W.nat (j s))) (l : m.poly (fun s => W.nat (i s)))
    (a : m.poly x) :
    m.poly (fun s => seq (layer (B s) (J s) (n s) (P s) (j s) (i s) (x s))) := by
  have prev := m.left (m.left m.identity)
  exact indexed_poly a (fun s => path (B s) (J s) (n s) (P s) (j s) (i s))
    (path_poly (m.compose prev b) (m.compose prev d) (m.compose prev u) (m.compose prev v)
      (m.compose prev r) (m.compose prev l) (number (m.right (m.left m.identity)))
      (m.right m.identity))

theorem job_poly {B J n j : W → ℕ} {x : W → W}
    (b : m.poly (fun s => W.nat (B s))) (d : m.poly (fun s => W.nat (J s)))
    (u : m.poly (fun s => W.nat (n s))) (r : m.poly (fun s => W.nat (j s)))
    (a : m.poly x) :
    m.poly (fun s => seq (job (B s) (J s) (n s) (j s) (x s))) := by
  have prev := m.left (m.left m.identity)
  exact indexed_poly a (fun s => layer (B s) (J s) (n s) (x s).list.length (j s))
    (layer_poly (m.compose prev b) (m.compose prev d) (m.compose prev u)
      (m.compose prev (m.len a)) (m.compose prev r) (number (m.right (m.left m.identity)))
      (m.right m.identity))

theorem emit_poly (m : Native D) : m.poly emit := by
  have a := m.right (m.right m.identity)
  have n := m.len a
  have prev := m.left (m.left m.identity)
  exact m.pair n (indexed_poly a (fun s => job s.fst.num s.snd.fst.num s.snd.snd.list.length)
    (job_poly (number (m.left prev)) (number (m.left (m.right prev)))
      (m.compose prev n) (number (m.right (m.left m.identity))) (m.right m.identity)))

theorem emit_eq {n P : ℕ} (a : Choices n P) :
    emit (encChoices a) = W.pair (.nat n) (seq (a.roster.map (fun v =>
      W.pair (.nat (a.key v)) (.pair (.nat v.job) (.nat (a.power v)))))) := by
  simp only [emit,encChoices,W.snd,W.fst,W.num,indexed_seq,job,layer,path,
    list_seq,List.length_map,List.length_range,Choices.roster,List.map_flatMap,List.map_map]
  rfl

end VisitScan

theorem visits_program {D : Class} (m : Native D) :
    ∃ f, m.poly f ∧ ∀ {n P} (a : Choices n P),
      f (encChoices a) = W.pair (.nat n) (seq (a.roster.map (fun v =>
        W.pair (.nat (a.key v)) (.pair (.nat v.job) (.nat (a.power v)))))) :=
  ⟨VisitScan.emit,VisitScan.emit_poly m,fun a => VisitScan.emit_eq a⟩

#print axioms visits_program

end SharpFlow.Advice.Eliminate.UniformWork
