import UniformWorkCheck
import UniformWorkHeader
import JointUnpack

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.CurrentPaths.Joint.Forest (turns)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

def encMode (b : Bool × Bool) := W.pair (.bit b.1) (.bit b.2)
def encSymbol (s : PathWork.Symbol) : W :=
  .pair (encMode s.1) (seq (s.2.toList.map W.nat))
def encRow (r : Array PathWork.Symbol) : W := seq (r.toList.map encSymbol)
def encRows (rs : Array (Array PathWork.Symbol)) : W := seq (rs.toList.map encRow)

namespace RowProgram

/-- Fill the explicit index array for the variable number of ports. -/
theorem turn_indices (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    m.poly (fun s => seq ((List.range (turns ((u s).list.length+2))).map W.nat)) := by
  have t := check_log h (check_indices h hu (.pred (.power .param 60)))
  simp only [list_seq,List.length_map,List.length_range,CheckWork.Dim.val] at t
  refine check_range h hu (m.add t (m.const (.nat 1)))
    ((CheckWork.Small.par.pow 60).add (CheckWork.Small.const 1)) ?_
  intro s
  exact (CheckWork.turns_bound _).trans (Nat.succ_le_succ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (u s).len_bound _) _))

theorem radix (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    m.poly (fun s => W.nat (CheckWork.radix (u s).list.length)) := by
  have e := check_power h (m.const (.nat (2^13))) (turn_indices h hu)
  simp only [list_seq,List.length_map,List.length_range,W.num] at e
  exact e

theorem branch {v : W → Nat} (hv : m.poly (fun s => W.nat (v s))) :
    m.poly (fun s => encMode (CheckWork.branch (v s))) := by
  have p := m.lt hv (m.const (.nat (2^25)))
  have q := m.lt hv (m.const (.nat (2^26-1)))
  have r := m.branch p (m.const (encMode (true,false)))
    (m.branch q (m.const (encMode (false,true))) (m.const (encMode (true,true))))
  apply native_congr r
  intro s
  simp only [CheckWork.branch,W.num,W.ok,decide_eq_true_eq,apply_ite encMode]

/-- Each j-th digit uses a unary exponent, obtained from the first
j slots of the same index array. Even for arbitrary machine inputs the
prefix length cannot exceed the number of available slots. -/
theorem ports (h : CheckOps m) {u : W → W} (hu : m.poly u)
    {v : W → Nat} (hv : m.poly (fun s => W.nat (v s))) :
    m.poly (fun s => seq ((CheckWork.expand (u s).list.length (v s)).2.map W.nat)) := by
  have idx := turn_indices h hu
  have left := m.left m.identity
  have unit := m.const (.nat (2^13))
  have part := slice_take (m.compose left idx) (m.right m.identity)
  have pw := check_power h unit part
  have div := m.div (m.compose left (m.mod hv (radix h hu))) pw
  have out := m.map idx (m.mod div unit)
  apply native_congr out
  intro s
  simp only [CheckWork.expand,list_seq,List.map_map,Function.comp_def,W.num,W.fst,W.snd,
    List.length_take,List.length_map,List.length_range]
  apply congrArg seq
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  intro j hj _
  have lt : j < turns ((u s).list.length+2) := by simpa only [List.length_map,List.length_range] using hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,min_eq_left lt.le]

def unpack (i a : Nat) : W :=
  .pair (encMode (CheckWork.expand i a).1) (seq ((CheckWork.expand i a).2.map W.nat))

theorem unpack_poly (h : CheckOps m) {u : W → W} (hu : m.poly u)
    {v : W → Nat} (hv : m.poly (fun s => W.nat (v s))) :
    m.poly (fun s => unpack (u s).list.length (v s)) := by
  have a := m.div hv (radix h hu)
  simp only [W.num] at a
  exact m.pair (branch a) (ports h hu hv)

def entry (i : Nat) (xs : Bits) (r k : Nat) :=
  let v := CheckWork.raw i xs r k
  unpack i (if v < CheckWork.A i then v else 0)

/-- One table probe with two bound indices. The range test reuses
the returned numeral and maps malformed entries to symbol zero. -/
theorem entry_poly (h : CheckOps m) {u x r k : W → W}
    (hu : m.poly u) (hx : m.poly x) (hr : m.poly r) (hk : m.poly k) :
    m.poly (fun s => entry (u s).list.length ((x s).list.map W.ok) (r s).num (k s).num) := by
  have read := check_eval h CheckWork.fetch hu hx (m.const .nil)
    (m.pair hr (m.pair hk (m.const .nil)))
  have dim := check_dim h hu CheckWork.dA
  have a := m.left m.identity
  have limit := m.branch (m.lt a (m.right m.identity)) a (m.const (.nat 0))
  have ok := m.compose (m.pair read dim) limit
  simp only [W.list,List.map_cons,List.map_nil,CheckWork.dimA,
    W.fst,W.snd,W.num,W.ok,decide_eq_true_eq,←apply_ite W.nat] at ok
  exact unpack_poly h hu ok


theorem table {α : Type} {n : W → Nat}
    (encode : α → W) (f : ∀ s, Fin (n s) → α)
    (idx : m.poly (fun s => seq ((List.range (n s)).map W.nat)))
    {p : W → W} (hp : m.poly p)
    (correct : ∀ s (j : Fin (n s)), p (.pair s (.nat j.val)) = encode (f s j)) :
    m.poly (fun s => seq ((PathWork.build (f s)).toList.map encode)) := by
  apply native_congr (m.map idx hp)
  intro s
  simp only [PathWork.build,List.toList_toArray,list_seq,List.map_map,Function.comp_def]
  apply congrArg seq
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  intro j hj _
  have hj' : j < n s := by simpa only [List.length_map,List.length_range] using hj
  simpa only [List.getElem_map,List.getElem_range,List.getElem_ofFn] using correct s ⟨j,hj'⟩

theorem one (h : CheckOps m) :
    m.poly (fun s => encRows (Wiring.toRows s.fst.list.length (s.snd.list.map W.ok))) := by
  have left := m.left m.identity
  have two := m.left left
  have three := m.left two
  have probe := entry_poly h three (m.right two) (m.right left) (m.right m.identity)
  have cols := check_indices h two CheckWork.dW
  have rows := check_indices h left CheckWork.dR
  simp only [CheckWork.dimW] at cols
  simp only [CheckWork.dimR] at rows
  unfold encRows Wiring.toRows
  refine table (n:=fun s => CheckWork.R s.fst.list.length) encRow (fun s r => PathWork.build
    (Wiring.tile s.fst.list.length (s.snd.list.map W.ok) r)) rows (m.map cols probe) ?_
  intro s r
  simp only [W.fst,W.snd,W.num,list_seq,List.map_map,Function.comp_def,encRow,
    PathWork.build,List.toList_toArray]
  apply congrArg seq
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn,CheckWork.dimW]
  intro k hk _
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  simp only [entry,unpack,Wiring.tile,encSymbol,List.toList_toArray]

end RowProgram

/-- The request need not be a valid packed table. Every out-of-range
entry follows the same fallback as Wiring.tile. -/
theorem rows_program (h : CheckOps m) :
    ∃ f, m.poly f ∧ ∀ u : W, ∀ w : Bits,
      f (.pair u (bits w)) = encRows (Wiring.toRows u.list.length w) := by
  refine ⟨_,RowProgram.one h,?_⟩
  intro u w
  simp only [W.fst,W.snd,bits_back]

#print axioms rows_program


end SharpFlow.Advice.Eliminate.UniformWork
