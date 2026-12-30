import Std
namespace SharpFlow.Advice
abbrev Bits := List Bool
def extension (test : Bits → Bool) (v : Bits) (n : Nat) :=
  ∃ w : Bits, w.length = n ∧ test (v ++ w) = true

def recover (ask : Bits → Nat → Bool) (v : Bits) : Nat → Bits
  | 0 => v
  | n+1 => if ask (v ++ [false]) n then recover ask (v ++ [false]) n
           else recover ask (v ++ [true]) n

theorem length (ask : Bits → Nat → Bool) (v : Bits) (n : Nat) :
    (recover ask v n).length = n + v.length := by
  induction n generalizing v with
  | zero => simp [recover]
  | succ n ih =>
    rw [recover]
    split <;> simp only [ih,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem split_bit {test : Bits → Bool} {v : Bits} {n : Nat} (h : extension test v (n+1)) :
    extension test (v ++ [false]) n ∨ extension test (v ++ [true]) n := by
  obtain ⟨w,l,e⟩ := h
  cases w with
  | nil => simp at l
  | cons b p =>
    simp at l
    cases b
    · exact Or.inl ⟨p,l,by simpa using e⟩
    · exact Or.inr ⟨p,l,by simpa using e⟩

theorem succeeds {test : Bits → Bool} {ask : Bits → Nat → Bool} {n : Nat}
    (accurate : ∀ (v : Bits) k, v.length + k = n → (ask v k = true ↔ extension test v k))
    {v : Bits} {k : Nat} (size : v.length+k=n) (sat : extension test v k) :
    test (recover ask v k) = true := by
  induction k generalizing v with
  | zero =>
    obtain ⟨w,l,e⟩ := sat
    simp only [List.length_eq_zero_iff] at l
    simpa [l,recover] using e
  | succ k ih =>
    rw [recover]
    have eq (b : Bool) : (v ++ [b]).length+k = n := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    have dec := accurate _ _ (eq false)
    split
    next yes => exact ih (eq false) (dec.mp yes)
    next no => exact ih (eq true) ((split_bit sat).resolve_left (fun h => no (dec.mpr h)))

/-- Each advice tuple is used for a whole search. Direct checking
    prevents incorrect tuples from changing a negative answer. -/
def search (test : Bits → Bool) (n : Nat) (oracles : List (Bits → Nat → Bool)) : Bool :=
  oracles.any (fun ask => test (recover ask [] n))

theorem search_correct (test : Bits → Bool) (n : Nat) (oracles : List (Bits → Nat → Bool))
    (good : ∃ ask ∈ oracles, ∀ (v : Bits) k, v.length + k = n →
      (ask v k = true ↔ extension test v k)) :
    search test n oracles = true ↔ ∃ w : Bits, w.length = n ∧ test w = true := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨ask,_,ok⟩
    exact ⟨recover ask [] n,by simp [length],ok⟩
  · rintro ⟨w,l,h⟩
    obtain ⟨ask,mem,ok⟩ := good
    exact ⟨ask,mem,succeeds ok (by simp) ⟨w,l,by simpa using h⟩⟩
end SharpFlow.Advice
