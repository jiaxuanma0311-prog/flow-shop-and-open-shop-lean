import UniformWorkPrime
import UniformWorkHeader
import UniformWorkCheck
import CheckWorkLink
import JointTagReady
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open Closing Sampling.Flexible.Tagged Wiring

theorem row_program (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    ∃ v : W → W, m.poly v ∧ ∀ s, (v s).list.length = Prime.Search.rowIndex (u s).list.length := by
  refine row_unary hu ?_
  apply native_congr (m.add (check_log h (m.right hu)) (m.const (.nat 1)))
  intro s
  have e : (u s).snd.list.length = (u s).list.length - 1 := by
    cases u s <;> rfl
  rw [e]
  rfl

theorem table_length (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    m.poly (fun s => W.nat (CheckWork.numX (u s).list.length)) := by
  simp only [← CheckWork.dimX]
  exact check_dim h hu _

theorem proof_length (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    m.poly (fun s => W.nat (CheckWork.numY (u s).list.length)) := by
  simp only [← CheckWork.dimY]
  exact check_dim h hu _

def verifyPayload (q : Nat) (y : W) : W :=
  let n := CheckWork.numX q
  if y.list.length = n + CheckWork.numY q then
    .bit (CheckWork.run q ((y.list.take n).map W.ok) ((y.list.drop n).map W.ok))
  else .bit false

def decidePayload (g : W → W) (q : Nat) (y : W) : W :=
  if y.list.length = q + CheckWork.numX (Prime.Search.rowIndex q) then
    g (.pair (.nat q) y)
  else .bit false

def body (g : W → W) (s : W) : W :=
  let q := s.snd.fst.list.length
  let y := s.snd.snd
  if s.fst.ok then verifyPayload q y else decidePayload g q y

theorem body_poly (h : CheckOps m) {g : W → W} (hg : m.poly g) : m.poly (body g) := by
  have u := m.left (m.right m.identity)
  have y := m.right (m.right m.identity)
  have n := table_length h u
  have guardT := m.eq (m.len y) (m.add n (proof_length h u))
  have test := check_run h u (slice_take y n) (slice_drop y n)
  obtain ⟨v,hv,eq⟩ := row_program h u
  have width := table_length h hv
  simp only [eq] at width
  have guardD := m.eq (m.len y) (m.add (m.len u) width)
  have call := m.compose (m.pair (m.len u) y) hg
  have reject := m.const (.bit false)
  have p := m.branch (m.left m.identity) (m.branch guardT test reject)
    (m.branch guardD call reject)
  apply native_congr p
  intro s
  simp only [body,verifyPayload,decidePayload,W.nat.injEq,decide_eq_true_eq,list_seq,
    show ∀ n, (W.nat n).num = n from fun _ => rfl,
    show ∀ b, (W.bit b).ok = b from fun _ => rfl]

theorem dispatch_program (h : CheckOps m) {g : W → W} (hg : m.poly g)
    (solve : Nat → Bits → Bits → Bool)
    (onLength : ∀ x t : Bits, t.length = CheckWork.numX (Prime.Search.rowIndex x.length) →
      g (.pair (.nat x.length) (bits (x++t))) = W.bit (solve x.length x t)) :
    ∃ p, m.poly p ∧ ∀ xs, p (bits xs) = W.bit (dispatch format CheckWork.run solve xs) := by
  obtain ⟨p,hp,act⟩ := header_program (body_poly h hg)
  refine ⟨p,hp,?_⟩
  rintro (_|⟨b,ys⟩)
  · exact act []
  simp only [act,dispatch]
  cases hc : Codec.count ys with
  | none => rfl
  | some a =>
    obtain ⟨n,y⟩ := a
    have available := unary_available hc
    rw [bits_length] at available
    cases b with
    | true =>
      simp only [body,W.fst,W.snd,W.ok,available,↓reduceIte,verifyPayload,bits_length,
        List.map_take,List.map_drop,bits_back,format]
      split <;> rfl
    | false =>
      simp only [body,W.fst,W.snd,W.ok,available,Bool.false_eq_true,↓reduceIte,decidePayload,
        bits_length,format]
      split
      · rename_i l
        have eq : (y.take n).length = n := by rw [List.length_take,l]; omega
        have t : (y.drop n).length = CheckWork.numX (Prime.Search.rowIndex (y.take n).length) :=
          by rw [List.length_drop,l,eq]; omega
        have out := onLength (y.take n) (y.drop n) t
        rwa [eq,List.take_append_drop] at out
      · rfl

end SharpFlow.Advice.Eliminate.UniformWork
