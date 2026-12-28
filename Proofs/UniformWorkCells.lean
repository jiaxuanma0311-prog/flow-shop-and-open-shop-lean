import UniformWorkVisits
import UniformWorkSafeCore

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open SharpFlow.Tests.Ports.Numbered
set_option maxHeartbeats 1700000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

/-- The input carries only B, J, and the three-dimensional array of
    numeric records. There are no paths inside this array. -/
def encCells (B J n P : ℕ) (left : ℕ → ℕ → ℕ)
    (shift exp seed : ℕ → ℕ → ℕ → ℕ) : W :=
  .pair (.nat B) (.pair (.nat J) (seq ((List.range n).map fun j =>
    seq ((List.range P).map fun i =>
      seq ((List.range P).map fun k =>
        W.pair (.nat (left j i)) (.pair (.nat (shift j i k))
          (.pair (.nat (exp j i k)) (.nat (seed j i k)))))))))

namespace CellScan
variable {D : Class} {m : Native D}

/-- Read only the requested prefix. On malformed inputs the number of
    reads is capped by the size of the explicit row that is present. -/
def prefixPath (a : W) (P e z : ℕ) : W :=
  let row := SafeScan.lookup (SafeScan.lookup a e) z
  let L := min (Window.lengthAt P e) row.list.length
  seq ((List.range L).map (SafeScan.read a e z))

def fill (a : W) (P : ℕ) (c : W) : W :=
  .pair c.fst (.pair c.snd.fst (.pair c.snd.snd.fst
    (prefixPath a P c.snd.snd.fst.num c.snd.snd.snd.num)))

def layer (a : W) (P : ℕ) (r : W) := seq (r.list.map (fill a P))
def job (a : W) (r : W) := seq (r.list.map (layer a r.list.length))

/-- The first component is the raw path table and the second is the
    input of encCells. Each job already has one row per field element. -/
def program (s : W) : W :=
  .pair s.snd.fst (.pair s.snd.snd.fst (seq (s.snd.snd.snd.list.map (job s.fst))))

theorem prefix_poly (h : CheckOps m) {a u : W → W} {e z : W → ℕ}
    (ha : m.poly a) (hu : m.poly u)
    (he : m.poly (fun s => W.nat (e s))) (hz : m.poly (fun s => W.nat (z s))) :
    m.poly (fun s => prefixPath (a s) (u s).list.length (e s) (z s)) := by
  have row := m.key (m.key ha he (m.const .nil)) hz (m.const .nil)
  have short := slice_take row (SafeScan.window_poly h hu he)
  have idx := m.tabs short 1 0
  have prev := m.left m.identity
  have out := m.map idx (SafeScan.read_poly (m.compose prev ha)
    (m.compose prev he) (m.compose prev hz) (SafeScan.numeral (m.right m.identity)))
  simp only [list_seq,List.length_take,W.num,Nat.one_mul,Nat.add_zero,List.map_map,
    Function.comp_def,W.fst,W.snd] at out
  exact out

theorem fill_poly (h : CheckOps m) {a u c : W → W}
    (ha : m.poly a) (hu : m.poly u) (hc : m.poly c) :
    m.poly (fun s => fill (a s) (u s).list.length (c s)) := by
  have e := m.left (m.right (m.right hc))
  have z := m.right (m.right (m.right hc))
  have path := prefix_poly h ha hu (SafeScan.numeral e) (SafeScan.numeral z)
  exact m.pair (m.left hc) (m.pair (m.left (m.right hc)) (m.pair e path))

theorem layer_poly (h : CheckOps m) {a u r : W → W}
    (ha : m.poly a) (hu : m.poly u) (hr : m.poly r) :
    m.poly (fun s => layer (a s) (u s).list.length (r s)) := by
  have prev := m.left m.identity
  have out := m.map hr (fill_poly h (m.compose prev ha) (m.compose prev hu) (m.right m.identity))
  exact out

theorem job_poly (h : CheckOps m) {a r : W → W} (ha : m.poly a) (hr : m.poly r) :
    m.poly (fun s => job (a s) (r s)) := by
  have prev := m.left m.identity
  have out := m.map hr (layer_poly h (m.compose prev ha) (m.compose prev hr) (m.right m.identity))
  exact out

theorem program_poly (h : CheckOps m) : m.poly program := by
  have data := m.right m.identity
  have jobs := m.map (m.right (m.right data))
    (job_poly h (m.left (m.left m.identity)) (m.right m.identity))
  exact m.pair (m.left data) (m.pair (m.left (m.right data)) jobs)

theorem prefix_eq (a : MatrixWork.PathTable) (P e z : ℕ) (f : ℕ → ℕ)
    (stored : ∀ t, t < 4^(P-e) → MatrixWork.fetch a e z t = some (f t)) :
    prefixPath (encPaths a) P e z = seq ((List.range (4^(P-e))).map fun t => W.nat (f t)) := by
  let row := SafeScan.lookup (SafeScan.lookup (encPaths a) e) z
  have get (t : ℕ) (ht : t < 4^(P-e)) :
      SafeScan.read (encPaths a) e z t = W.nat (f t) := by
    rw [SafeScan.read_eq,stored t ht]
    rfl
  have enough : 4^(P-e) ≤ row.list.length := by
    by_contra! h
    have err := get row.list.length h
    change row.list[row.list.length]?.getD W.nil = W.nat _ at err
    rw [List.getElem?_eq_none le_rfl] at err
    contradiction
  dsimp only [row] at enough
  simp only [prefixPath,Window.lengthAt,min_eq_left enough]
  apply congrArg seq
  apply List.map_congr_left
  intro t ht
  exact get t (List.mem_range.mp ht)

theorem program_eq {n P : ℕ} (c : Choices n P) (seed : ℕ → ℕ → ℕ → ℕ)
    (a : MatrixWork.PathTable)
    (stored : ∀ j i k t, t < 4^(P-c.exp j i k) →
      MatrixWork.fetch a (c.exp j i k) (seed j i k) t = some (c.path j i k t)) :
    program (.pair (encPaths a) (encCells c.B c.J n P c.left c.shift c.exp seed)) =
      encChoices c := by
  have exactPath (j i k : ℕ) := prefix_eq a P (c.exp j i k) (seed j i k)
    (c.path j i k) (stored j i k)
  simp only [program,encCells,encChoices,W.snd,W.fst,W.num,list_seq,List.map_map,
    Function.comp_def,job,layer,fill,List.length_map,List.length_range,exactPath]

end CellScan

open FlowShop.Game FlowShop.Game.Projection

section
variable {E X Y H S I J : Type} {t N : ℕ} [Fact (t+1).Prime]
    [LinearOrder I] [DecidableEq J] [DecidableEq X]
    {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
    [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [NeZero N] (s : MatrixWork.Source G B (Fin N))

noncomputable def sourceCells : W :=
  encCells s.width s.paths.size s.count (t+1) s.data.left s.digit s.level
    (fun j i k => (s.sample j i k).2.val)

/-- The semantic hypothesis is the successful return of Safe.read.
    Its presence certificate covers every path address used below. -/
theorem cells_source {a : MatrixWork.PathTable} {limit : ℕ}
    (ok : Safe.read (t+1) N limit a = some s.paths) :
    CellScan.program (.pair (encPaths a) (sourceCells s)) = encChoices s.choices := by
  apply CellScan.program_eq s.choices (fun j i k => (s.sample j i k).2.val)
  intro j i k r hr
  have lt : s.level j i k < t+1 := ZMod.val_lt _
  change r < 4^(t+1-s.level j i k) at hr
  change MatrixWork.fetch a (s.level j i k) (s.sample j i k).2.val r =
    some (MatrixWork.pathAt s.paths (s.level j i k) (s.sample j i k).2 r)
  rw [MatrixWork.pathAt,dif_pos hr]
  exact (Safe.sound ok).2.1 _ lt (s.sample j i k).2 ⟨r,hr⟩

/-- Express the same input through the upstream indexed data and the
    supplied window size. No reconstructed path is needed to fill it. -/
theorem sourceCells_eq {a : MatrixWork.PathTable} {limit : ℕ}
    (ok : Safe.read (t+1) N limit a = some s.paths) :
    sourceCells s =
      encCells s.width limit s.count (t+1) s.data.left
        (fun j i k => (s.data.signal j i k).shift)
        (fun j i k => (s.data.signal j i k).power)
        (fun j i k => (s.sample j i k).2.val) := by
  have shift : (fun j i k => (s.data.signal j i k).shift) = s.digit :=
    funext fun j => funext fun i => funext fun k => s.describes.shift j i k
  have power : (fun j i k => (s.data.signal j i k).power) = s.level :=
    funext fun j => funext fun i => funext fun k => s.describes.power j i k
  rw [sourceCells,(Safe.sound ok).1,shift,power]
end

theorem cells_program {D : Class} {m : Native D} (h : CheckOps m) :
    m.poly CellScan.program :=
  CellScan.program_poly h

#print axioms cells_source
#print axioms cells_program
end SharpFlow.Advice.Eliminate.UniformWork

