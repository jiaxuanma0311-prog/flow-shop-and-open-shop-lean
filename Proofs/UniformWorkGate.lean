import UniformWorkFinite
import UniformWorkRead
import UniformWorkHeader
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open Closing Closing.Codec Sampling.Flexible.Tagged

/-- The reader is evaluated once before the gate. The first component
of a successful record stores the unread advice. -/
def splitInput (u : W) : W :=
  let raw := u.snd
  .pair (.pair (seq (raw.list.take u.fst.num)) (W.nat raw.list.length))
    (((Reader.result (Reader.scan (raw.list.map W.ok)).state).map
      (fun b => encData b.view)).getD W.nil)

def route (B : Nat) (go : W → W) (s : W) : W :=
  if s.snd = .nil then .bit false
  else if s.fst.snd.num - s.snd.fst.list.length = s.fst.fst.list.length then
    if s.fst.fst.list.length ≤ B then finiteLookup B s.fst.fst
    else go (.pair s.fst.fst s.snd)
  else .bit false

def gateProgram (B : Nat) (go : W → W) (s : W) := route B go (splitInput s)

theorem gate_poly (h : CheckOps m) (B : Nat) {go : W → W} (hg : m.poly go) :
    m.poly (gateProgram B go) := by
  have l := m.left m.identity
  have r := m.right m.identity
  have x := m.left l
  have initial := m.pair (m.pair (slice_take r l) (m.len r)) (read_run (reader_ops h) r)
  have short := m.compose x (finite_poly m B)
  have long := m.compose (m.pair x r) hg
  have out := m.branch (m.le (m.len x) (m.const (.nat B))) short long
  have len := m.eq (m.sub (m.right l) (m.len (m.left r))) (m.len x)
  have reject := m.const (.bit false)
  have body := m.branch (m.eq r (m.const .nil)) reject (m.branch len out reject)
  apply m.compose initial
  change m.poly (route B go)
  apply native_congr body
  intro s
  simp only [route,W.ok,W.num,decide_eq_true_eq,W.nat.injEq]

/-- No condition on rejected records. The large-case code is consulted
only when the declared prefix and the parsed prefix agree, and the
unread suffix is exactly the argument selected by the outer split. -/
theorem gate_value (B : Nat) (go : W → W) (x t : Bits)
    (step : Reader.Parsed → Bool)
    (correct : ∀ b : Reader.Parsed, B < x.length → b.requestBits = x → b.view.w = t →
      go (.pair (bits x) (encData b.view)) = W.bit (step b)) :
    gateProgram B go (.pair (.nat x.length) (bits (x++t))) =
      W.bit ((stage B x.length x t).1.elim id step) := by
  simp only [gateProgram,splitInput,W.fst,W.snd,W.num,bits_take,bits_back,bits_length,
    List.take_left,stage,↓reduceIte,Reader.gate]
  cases h : Reader.result (Reader.scan (x ++ t)).state with
  | none => rfl
  | some b =>
    change route B go (.pair (.pair (bits x) (.nat (x++t).length)) (encData b.view)) = _
    simp only [route,W.snd,W.fst,encData_ne,↓reduceIte,bits_length,W.num,encData]
    have eq : (x++t).length - b.view.w.length = Reader.cut (x++t) b := by
      simp only [Reader.cut,Reader.Parsed.view,Array.length_toList]
    simp only [W.pair.injEq,reduceCtorEq,↓reduceIte]
    rw [eq]
    by_cases c : Reader.cut (x++t) b = x.length
    · rw [if_pos c,if_pos c]
      obtain ⟨_,l,r⟩ := Reader.cut_correct h
      rw [c,List.take_left] at l
      rw [c,List.drop_left] at r
      by_cases sh : x.length ≤ B
      · rw [if_pos sh,if_pos sh,l]
        exact finite_value B b (by rwa [←l])
      · rw [if_neg sh,if_neg sh]
        exact correct b (lt_of_not_ge sh) l.symm r.symm
    · rw [if_neg c,if_neg c]
      rfl

end SharpFlow.Advice.Eliminate.UniformWork
