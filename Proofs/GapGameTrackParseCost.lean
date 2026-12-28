import GapGameTrackParseCorrect
import GapGameTrackClosing

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

/-- Maximum of the register counters and allocated lengths of the
data arrays at the current step. -/
def needSize : Need → ℕ
  | .left es n | .right es n _ | .out es n _ _ => max es.size n

def fieldSize : Field → ℕ
  | .key f => f.1.size
  | .prefix f x => max f.1.size x.size

def countSize : Counter → ℕ
  | .equations => 0
  | .index w _ => needSize w
  | .size u => fieldSize u
  | .missing f x v => max (max f.1.size x.size) v.size

def space : State → ℕ
  | .count u n => max (countSize u) n
  | .port w | .tag w _ => needSize w
  | .copy u n xs => max (fieldSize u) (max n xs.size)
  | .advice a =>
    max (max (max a.form.1.size a.x.size) a.v.size) (max a.k a.advice.size)

theorem emit_space (f : Field) (xs : Array Bool) :
    space (emit xs f) = max (fieldSize f) xs.size := by
  cases f <;> simp [space,emit,countSize,fieldSize]

theorem submit_space (p : Port) (w : Need) :
    space (submit p w) ≤ needSize w + 1 := by
  cases w with
  | left es n => cases n <;> simp [submit,space,needSize,fieldSize,countSize]; omega
  | right | out => simp [submit,space,needSize] <;> omega

theorem next_space (s : State) (b : Bool) : space (next s b) ≤ space s+1 := by
  cases s with
  | count u n =>
    cases b with
    | true => simp only [next,space];omega
    | false =>
      cases u with
      | equations => simp [next,dispatch,space,needSize,countSize]
      | index w flag =>
        apply (submit_space _ w).trans
        simp [space,countSize]
      | size u =>
        cases n with
        | zero => rw [next,dispatch,emit_space];simp [space,countSize]
        | succ => simp only [next,dispatch,space,countSize,Array.size_empty];omega
      | missing => simp [next,dispatch,space,countSize]
  | port => simp [next,space]
  | tag w t =>
    cases t with
    | false => exact submit_space _ _
    | true => simp [next,space,countSize]
  | copy u n xs =>
    cases n with
    | zero => rw [next,emit_space];simp only [space,Array.size_push];omega
    | succ => simp only [next,space,Array.size_push];omega
  | advice => simp only [next,space,Array.size_push];omega

theorem peak (p : Bits) : space (p.foldl next initial) ≤ p.length := by
  induction p using List.reverseRecOn with
  | nil => exact Nat.le_refl 0
  | append_singleton p b ih =>
    rw [List.foldl_append,List.length_append]
    exact (next_space _ _).trans (Nat.add_le_add_right ih 1)

/-- A valid request is decoded into actual arrays in one clock tick
per input bit plus the end test. The same budget used for the tape
simulation bounds this time as a function of the query length alone. -/
theorem request_array (r : Request) :
    ∃ p : Parsed, result (scan r.bits).state = some p ∧
      p.view = ⟨r.F,r.x,r.v,r.k,r.w⟩ ∧
      (scan r.bits).steps ≤ (r.q+2)^Track.span 0 ∧
      (∀ u v : Bits, r.bits = u ++ v → space (u.foldl next initial) ≤ r.bits.length) := by
  obtain ⟨h,clocked,_⟩ := request r
  obtain ⟨p,hp,e⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p,hp,e,?_,?_⟩
  · rw [clocked]
    exact Track.span_bound (c:=0) r (Nat.zero_le _)
  · intro u v eq
    exact (peak u).trans (by rw [eq,List.length_append];omega)

#print axioms request_array

end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
