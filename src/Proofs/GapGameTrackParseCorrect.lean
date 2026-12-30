import GapGameTrackParseSpec

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

theorem sized (u : Field) (r : Bits) :
    rest r (.count (.size u) 0) =
      (payload r).bind (fun a => filled a.1 a.2 u) := by
  simp only [rest,payload,Option.bind_eq_bind]
  cases count r with
  | none => rfl
  | some a =>
    rcases a with ⟨n,xs⟩
    by_cases le : n ≤ xs.length <;> simp [le,counted,bytes]

theorem after_emit (u : Field) (xs : Array Bool) (r : Bits) :
    rest r (emit xs u) = filled xs.toList r u := by
  cases u with
  | key f =>
    rw [emit,sized]
    rfl
  | «prefix» f x =>
    simp only [emit,rest,filled,lastField,counted,Nat.zero_add]
    rfl

theorem after_submit (w : Need) (p : Port) (r : Bits) :
    rest r (submit p w) = supplied p r w := by
  cases w with
  | left es n =>
    cases n with
    | zero => rw [submit,sized];rfl
    | succ n => rfl
  | right => rfl
  | out es n a b => exact waiting_left _ _ _

theorem after_count (u : Counter) (n : ℕ) (r : Bits) :
    rest r (dispatch n u) = counted n r u := by
  cases u with
  | equations => exact waiting_left _ _ _
  | index w b => exact after_submit w _ _
  | size u =>
    cases n with
    | zero =>
      simp [dispatch,after_emit,counted,bytes]
    | succ => rfl
  | missing => rfl

theorem copy_step (u : Field) (n : ℕ) (xs : Array Bool) (b : Bool) (r : Bits) :
    rest r (next (.copy u n xs) b) = bytes u (n+1) xs.toList (b::r) := by
  cases n with
  | zero =>
    simp [next,after_emit,bytes]
  | succ n =>
    simp [next,rest,bytes]

theorem step_spec (s : State) (b : Bool) (r : Bits) :
    rest r (next s b) = rest (b::r) s := by
  cases s with
  | count u n =>
    cases b with
    | false =>
      exact after_count u n r
    | true =>
      simp only [next,rest,count]
      cases count r with
      | none => rfl
      | some a => simp [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | port => rfl
  | tag w a =>
    cases a with
    | false => exact after_submit _ _ _
    | true =>
      cases b <;> simp only [next,rest,waiting,port] <;>
        cases count r <;> simp [counted]
  | copy u n xs => exact copy_step u n xs b r
  | advice a => simp [next,rest,Parsed.view]

theorem finish (s : State) : (result s).map Parsed.view = rest [] s := by
  cases s with
  | count => rfl
  | port => rfl
  | tag w b => cases b <;> rfl
  | copy u n xs => simp [result,rest,bytes]
  | advice a => simp [result,rest,Parsed.view]

theorem run_spec (s : State) (a : Array Label) (r : Bits) :
    (result (run s a r).state).map Parsed.view = rest r s := by
  induction r generalizing s a with
  | nil => exact finish s
  | cons b r ih =>
    exact (ih (next s b) (a.push (label s))).trans (step_spec s b r)

theorem correct (x : Bits) : (result (scan x).state).map Parsed.view = parse x :=
  (run_spec initial #[] x).trans (rest_initial x)

theorem request (r : Request) :
    (result (scan r.bits).state).map Parsed.view = some ⟨r.F,r.x,r.v,r.k,r.w⟩ ∧
      (scan r.bits).steps = r.bits.length+1 ∧ (scan r.bits).tags.size = r.bits.length := by
  rw [correct]
  exact ⟨parse_ok r.F r.x r.v r.w r.k,clock _⟩

#print axioms correct
#print axioms request

end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
