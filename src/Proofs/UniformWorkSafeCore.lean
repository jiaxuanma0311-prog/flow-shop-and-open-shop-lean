import UniformWorkPrime
import JointStagePaths
import UniformWorkCheckDim
import UniformWorkSlice

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000

/-- Three explicit zero-based arrays. The sentinel for an absent entry
is nil, distinct in particular from the numeral 0. -/
def encPaths (a : MatrixWork.PathTable) : W :=
  seq (a.toList.map fun layer =>
    seq (layer.toList.map fun row => seq (row.toList.map W.nat)))

namespace SafeScan

def lookup (w : W) (k : ℕ) : W := w.list[k]?.getD .nil
def read (w : W) (e z j : ℕ) : W := lookup (lookup (lookup w e) z) j

theorem read_eq (a : MatrixWork.PathTable) (e z j : ℕ) :
    read (encPaths a) e z j = ((MatrixWork.fetch a e z j).map W.nat).getD .nil := by
  cases h₁ : a[e]? with
  | none => simp [read,lookup,encPaths,MatrixWork.fetch,h₁,W.list]
  | some layer =>
    cases h₂ : layer[z]? with
    | none => simp [read,lookup,encPaths,MatrixWork.fetch,h₁,h₂,W.list]
    | some row =>
      simp [read,lookup,encPaths,MatrixWork.fetch,h₁,h₂]

theorem present_eq (a : MatrixWork.PathTable) (e z j : ℕ) :
    (!decide (read (encPaths a) e z j = .nil)) = (MatrixWork.fetch a e z j).isSome := by
  rw [read_eq]
  cases MatrixWork.fetch a e z j <;> simp

theorem get_eq (a : MatrixWork.PathTable) (e z j : ℕ) :
    (read (encPaths a) e z j).num = (MatrixWork.fetch a e z j).getD 0 := by
  rw [read_eq]
  cases MatrixWork.fetch a e z j <;> rfl

def cell (w : W) (J e z j L : ℕ) : Bool :=
  let x := read w e z j
  (!decide (x = .nil) && decide (x.num < J)) &&
    (if j+1 < L then decide (x.num < (read w e z (j+1)).num) else true)

def line (w : W) (P J e z : ℕ) : Bool :=
  let L := Window.lengthAt P e
  (List.range L).all fun j => cell w J e z j L

def layer (w : W) (P N J e : ℕ) : Bool :=
  (List.range N).all fun z => line w P J e z

def test (w : W) (P N J : ℕ) : Bool :=
  decide (0 < J) && (List.range P).all fun e => layer w P N J e

private theorem all_fins (n : ℕ) (f : ℕ → Bool) (g : Fin n → Bool)
    (h : ∀ j : Fin n, f j.val = g j) :
    (List.range n).all f = (List.finRange n).all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,List.mem_finRange,forall_const]
  exact ⟨fun t j => (h j) ▸ t j.val j.isLt,fun t i hi => (h ⟨i,hi⟩).symm ▸ t ⟨i,hi⟩⟩

theorem test_eq (a : MatrixWork.PathTable) (P N J : ℕ) :
    test (encPaths a) P N J = Safe.check P N J a := by
  unfold test Safe.check
  apply congrArg (fun b => decide (0 < J) && b)
  apply all_fins
  intro e
  unfold layer
  apply all_fins
  intro z
  unfold line
  apply all_fins
  intro j
  simp only [cell,present_eq,get_eq,Safe.next,Safe.get]
  split <;> rfl

theorem test_run (a : MatrixWork.PathTable) (P N J : ℕ) :
    test (encPaths a) P N J = (Safe.run P N J a).1.isSome := by
  rw [test_eq]
  simp only [Safe.run,Safe.read]
  split
  · exact ‹Safe.check P N J a = true›
  · exact Bool.eq_false_iff.mpr ‹¬ Safe.check P N J a = true›

variable {D : Class} {m : Native D}

theorem read_poly {w : W → W} {e z j : W → ℕ}
    (hw : m.poly w) (he : m.poly (fun s => W.nat (e s)))
    (hz : m.poly (fun s => W.nat (z s))) (hj : m.poly (fun s => W.nat (j s))) :
    m.poly (fun s => read (w s) (e s) (z s) (j s)) :=
  m.key (m.key (m.key hw he (m.const .nil)) hz (m.const .nil)) hj (m.const .nil)

theorem numeral {w : W → W} (hw : m.poly w) :
    m.poly (fun s => W.nat (w s).num) :=
  m.add hw (m.const (.nat 0))

theorem cell_poly {w : W → W} {J e z j L : W → ℕ}
    (hw : m.poly w) (hJ : m.poly (fun s => W.nat (J s)))
    (he : m.poly (fun s => W.nat (e s))) (hz : m.poly (fun s => W.nat (z s)))
    (hj : m.poly (fun s => W.nat (j s))) (hL : m.poly (fun s => W.nat (L s))) :
    m.poly (fun s => W.bit (cell (w s) (J s) (e s) (z s) (j s) (L s))) := by
  have x := read_poly hw he hz hj
  have inc := m.add hj (m.const (.nat 1))
  have y := read_poly hw he hz inc
  have present := m.neg (m.eq x (m.const .nil))
  have step := m.branch (m.lt inc hL) (m.lt x y) (m.const (.bit true))
  apply native_congr (m.both (m.both present (m.lt x hJ)) step)
  intro s
  simp only [cell,W.ok,W.num,decide_eq_true_eq]
  by_cases k : j s + 1 < L s <;> simp only [k,↓reduceIte]

/-- A bounded universal loop implemented by filtering for failed tests. -/
theorem all_range {n : W → ℕ} (f : W → ℕ → Bool)
    (hn : m.poly (fun s => seq ((List.range (n s)).map W.nat)))
    (hf : m.poly (fun s => W.bit (f s.fst s.snd.num))) :
    m.poly (fun s => W.bit ((List.range (n s)).all (f s))) := by
  have bad := m.keep hn (m.neg hf)
  apply native_congr (m.eq bad (m.const .nil))
  intro s
  have eq (xs : List ℕ) : seq (xs.map W.nat) = .nil ↔ xs = [] := by
    cases xs <;> simp [seq]
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp only [list_seq,List.filter_map,Function.comp_def,W.fst,W.snd,W.num,W.ok,
    decide_eq_true_eq,eq,List.filter_eq_nil_iff,List.all_eq_true,Bool.not_eq_true,
    Bool.not_eq_false]
  simp

open CheckWork (Small)


theorem window_poly (h : CheckOps m) {u : W → W} {e : W → ℕ}
    (hu : m.poly u) (he : m.poly (fun s => W.nat (e s))) :
    m.poly (fun s => W.nat (Window.lengthAt (u s).list.length (e s))) := by
  have t := check_power h (m.const (.nat 4)) (slice_drop hu he)
  simp only [list_seq,List.length_drop,W.num] at t
  exact t

theorem window_range (h : CheckOps m) {u x : W → W} {e : W → ℕ}
    (hu : m.poly u) (hx : m.poly x)
    (hp : ∀ s, (u s).list.length = Prime.row (x s).list.length + 2)
    (he : m.poly (fun s => W.nat (e s))) :
    m.poly (fun s => seq ((List.range
      (Window.lengthAt (u s).list.length (e s))).map W.nat)) := by
  refine check_range h hx (window_poly h hu he) (Small.par.pow (4*2)) ?_
  intro s
  have lim : Window.lengthAt (u s).list.length (e s) ≤ 2^(2*(u s).list.length) := by
    rw [Window.lengthAt,pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.sub_le _ _)
  exact (from_prime (hp s) lim).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (x s).len_bound _) _)

theorem line_poly (h : CheckOps m) {u x w : W → W} {J e z : W → ℕ}
    (hu : m.poly u) (hx : m.poly x)
    (hp : ∀ s, (u s).list.length = Prime.row (x s).list.length + 2)
    (hw : m.poly w) (hJ : m.poly (fun s => W.nat (J s)))
    (he : m.poly (fun s => W.nat (e s))) (hz : m.poly (fun s => W.nat (z s))) :
    m.poly (fun s => W.bit (line (w s) (u s).list.length (J s) (e s) (z s))) := by
  apply all_range (fun s j => cell (w s) (J s) (e s) (z s) j
    (Window.lengthAt (u s).list.length (e s))) (window_range h hu hx hp he)
  have l := m.left m.identity
  exact cell_poly (m.compose l hw) (m.compose l hJ) (m.compose l he) (m.compose l hz)
    (numeral (m.right m.identity)) (m.compose l (window_poly h hu he))

theorem layer_poly (h : CheckOps m) {u x w : W → W} {N J e : W → ℕ}
    (hu : m.poly u) (hx : m.poly x)
    (hp : ∀ s, (u s).list.length = Prime.row (x s).list.length + 2)
    (hw : m.poly w) (hN : m.poly (fun s => seq ((List.range (N s)).map W.nat)))
    (hJ : m.poly (fun s => W.nat (J s))) (he : m.poly (fun s => W.nat (e s))) :
    m.poly (fun s => W.bit (layer (w s) (u s).list.length (N s) (J s) (e s))) := by
  apply all_range (fun s z => line (w s) (u s).list.length (J s) (e s) z) hN
  have l := m.left m.identity
  exact line_poly h (m.compose l hu) (m.compose l hx) (fun s => hp s.fst)
    (m.compose l hw) (m.compose l hJ) (m.compose l he) (numeral (m.right m.identity))

theorem test_poly (h : CheckOps m) {u x w : W → W} {N J : W → ℕ}
    (hu : m.poly u) (hx : m.poly x)
    (hp : ∀ s, (u s).list.length = Prime.row (x s).list.length + 2)
    (hw : m.poly w) (hN : m.poly (fun s => seq ((List.range (N s)).map W.nat)))
    (hJ : m.poly (fun s => W.nat (J s))) :
    m.poly (fun s => W.bit (test (w s) (u s).list.length (N s) (J s))) := by
  have layers := m.tabs hu 1 0
  simp only [Nat.one_mul,Nat.add_zero] at layers
  have l := m.left m.identity
  have all := all_range (fun s e => layer (w s) (u s).list.length (N s) (J s) e) layers
    (layer_poly h (m.compose l hu) (m.compose l hx) (fun s => hp s.fst) (m.compose l hw)
      (m.compose l hN) (m.compose l hJ) (numeral (m.right m.identity)))
  exact m.both (m.lt (m.const (.nat 0)) hJ) all

theorem rowsize_poly (h : CheckOps m) {u : W → W} (hu : m.poly u) (b : ℕ) :
    m.poly (fun s => W.nat (PathWork.rowsize b (u s).list.length)) := by
  let k := b+793+1000
  have prod := check_power h (m.len hu) (m.const (seq (List.replicate k W.nil)))
  simp only [list_seq,List.length_replicate,W.num] at prod
  have pred := m.sub prod (m.const (.nat 1))
  simp only [W.num] at pred
  obtain ⟨v,hv,size⟩ := check_unary h hu pred (Small.par.pow k)
    (fun s => (Nat.sub_le _ _).trans
      (Nat.pow_le_pow_left ((u s).len_bound.trans (Nat.le_add_right _ _)) _))
  have r := m.add (check_log h hv) (m.const (.nat 1))
  simp only [W.num,size] at r
  exact r

theorem depth_poly {u : W → W} (hu : m.poly u) (b : ℕ) :
    m.poly (fun s => W.nat (PathWork.depth b (u s).list.length)) :=
  m.mul (m.const (.nat (3*(2*2^b+1)+20))) (m.len hu)

theorem label_poly (h : CheckOps m) {u : W → W} (hu : m.poly u) (b : ℕ) :
    m.poly (fun s => W.nat (2^PathWork.depth b (u s).list.length)) := by
  have t := check_pow h (m.tabs hu (3*(2*2^b+1)+20) 0)
  simp only [list_seq,List.length_map,List.length_range,Nat.add_zero] at t
  exact t

theorem seed_poly (h : CheckOps m) {u : W → W} (hu : m.poly u)
    (large : ∀ s, 2 ≤ (u s).list.length) (b : ℕ) :
    m.poly (fun s => W.nat (2^PathWork.seedSize b (u s).list.length)) := by
  have lg := check_log h hu
  have d := depth_poly hu b
  have bl := m.add (m.div d lg) (m.const (.nat 1))
  have r := rowsize_poly h hu b
  have n : m.poly (fun s => W.nat (PathWork.seedSize b (u s).list.length)) :=
    m.add (m.add lg (m.mul (m.const (.nat 2)) d)) (m.mul bl r)
  obtain ⟨v,hv,size⟩ := check_unary h hu n ((Small.const (PathWork.coeff b)).mul Small.par)
    (fun s => (PathWork.linear _ _ (large s)).trans (Nat.mul_le_mul_left _
      ((u s).len_bound.trans (Nat.le_add_right _ _))))
  have t := check_pow h hv
  simp only [size] at t
  exact t

theorem seed_range (h : CheckOps m) {u x : W → W} (hu : m.poly u) (hx : m.poly x)
    (hp : ∀ s, (u s).list.length = Prime.row (x s).list.length + 2) (b : ℕ) :
    m.poly (fun s => seq ((List.range
      (2^PathWork.seedSize b (u s).list.length)).map W.nat)) := by
  have large : ∀ s, 2 ≤ (u s).list.length := fun s => by rw [hp]; omega
  refine check_range h hx (seed_poly h hu large b) (Small.par.pow (4*PathWork.coeff b)) ?_
  intro s
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (PathWork.linear b _ (large s))
  exact (from_prime (hp s) bound).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (x s).len_bound _) _)

theorem row_count (h : CheckOps m) {x : W → W} (hx : m.poly x) :
    ∃ v, m.poly v ∧ ∀ s, (v s).list.length = Prime.row (x s).list.length := by
  have t := m.add (check_log h (slice_drop hx (m.const (.nat 1)))) (m.const (.nat 1))
  simp only [W.num,list_seq,List.length_drop] at t
  obtain ⟨v,hv,eq⟩ := row_unary hx t
  exact ⟨v,hv,fun s => (eq s).trans (Prime.Search.query _).2.1⟩

end SafeScan

/-- The length of x (the SAT request itself) anchors every iteration.
The first field is checked against the recomputed row even on arbitrary inputs. -/
def safeCheck (s : W) : W :=
  let i := Prime.row s.snd.fst.list.length
  let P := i + 2
  if s.fst = W.nat i then
    W.bit (SafeScan.test s.snd.snd P (2^PathWork.seedSize 26 P) (2^PathWork.depth 26 P))
  else W.bit false

theorem safeCheck_poly {D : Class} {m : Native D} (h : CheckOps m) :
    m.poly safeCheck := by
  have x := m.left (m.right m.identity)
  have a := m.right (m.right m.identity)
  obtain ⟨v,hv,eq⟩ := SafeScan.row_count h x
  let u := fun s => seq ((List.range (1*(v s).list.length+2)).map W.nat)
  have hu : m.poly u := m.tabs hv 1 2
  have hp : ∀ s, (u s).list.length = Prime.row s.snd.fst.list.length + 2 := by
    intro s
    simp only [u,list_seq,List.length_map,List.length_range,one_mul,eq]
  have run := SafeScan.test_poly h hu x hp a (SafeScan.seed_range h hu x hp 26)
    (SafeScan.label_poly h hu 26)
  have ok := m.eq (m.left m.identity) (m.len hv)
  apply native_congr (m.branch ok run (m.const (.bit false)))
  intro s
  simp only [safeCheck,W.ok,decide_eq_true_eq,hp,eq]

theorem safeCheck_table {i : ℕ} (x : Bits) (prime : i = Prime.row x.length)
    (a : MatrixWork.PathTable) :
    safeCheck (.pair (.nat i) (.pair (bits x) (encPaths a))) =
      W.bit (Safe.run (i+2) (2^PathWork.seedSize 26 (i+2))
        (2^PathWork.depth 26 (i+2)) a).1.isSome := by
  have len : (bits x).list.length = x.length := by simp [bits]
  simp only [safeCheck,W.fst,W.snd,len,←prime,↓reduceIte,SafeScan.test_run]

theorem safeCheck_fetch (H : SharpFlow.Tests.Ports.Numbered.Provider) {i : ℕ}
    (x w : Bits) (prime : i = Prime.row x.length) :
    safeCheck (.pair (.nat i) (.pair (bits x) (encPaths (Wiring.rawListing H i w)))) =
      W.bit (Wiring.fetchPaths H i w).1.isSome :=
  safeCheck_table x prime _

#print axioms safeCheck_poly
#print axioms safeCheck_fetch

end SharpFlow.Advice.Eliminate.UniformWork
