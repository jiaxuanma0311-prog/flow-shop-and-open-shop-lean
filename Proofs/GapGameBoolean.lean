import GapGameIteration

namespace FlowShop.Game.Projection
open Classical
noncomputable section

/-- Pure Boolean gate relations. The distinguished bit is required to be true. -/
structure Net (I : Type) where
  band : I → I → I → Prop
  bnot : I → I → Prop
  copy : I → I → Prop
  one : I → Prop
  zero : I → Prop

namespace Net
variable {I K : Type} [Field K] (C : Net I) (o : I)

def circuit : Circuit I where
  bit _ := True
  band := C.band
  bnot := C.bnot
  copy := C.copy
  one := C.one
  zero := C.zero
  band_bits := fun _ _ _ _ => ⟨trivial,trivial,trivial⟩

structure Accept (v : I → Bool) : Prop where
  ok : v o = true
  band : ∀ i j k, C.band i j k → v k = (v i && v j)
  bnot : ∀ i j, C.bnot i j → v j = !v i
  copy : ∀ i j, C.copy i j → v j = v i
  one : ∀ i, C.one i → v i = true
  zero : ∀ i, C.zero i → v i = false

def enc (x : Bool) : K := if x then 1 else 0
def dec (x : K) : Bool := decide (x = 1)

@[simp] theorem read_bit (b : Bool) : dec (enc (K:=K) b) = b := by
  cases b <;> simp [dec,enc]

theorem and_gate (b c : Bool) : enc (K:=K) (b && c) = enc b * enc c := by
  cases b <;> cases c <;> simp [enc]

theorem not_gate (b : Bool) : enc (K:=K) (!b) = 1 - enc b := by
  cases b <;> simp [enc]

theorem valid {v : I → Bool} (h : C.Accept o v) :
    Valid C.circuit o (enc (K:=K) ∘ v) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.ok,enc]
  · intro i _
    cases e : v i <;> simp [enc,e]
  · intro i j k a
    simp only [Function.comp_apply,h.band i j k a,and_gate]
  · intro i j a
    simp only [Function.comp_apply,h.bnot i j a,not_gate]
  · intro i j a
    simp only [Function.comp_apply,h.copy i j a]
  · intro i a
    simp [h.one i a,enc]
  · intro i a
    simp [h.zero i a,enc]

theorem accept {z : I → K} (h : Valid C.circuit o z) :
    C.Accept o (dec ∘ z) := by
  have bits (i : I) : enc (dec (z i)) = z i := by
    rcases boolean h i trivial with e|e <;> simp [e,enc,dec]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [dec,h.1]
  · intro i j k a
    have e : enc (K:=K) (dec (z k)) = enc (dec (z i) && dec (z j)) := by
      rw [and_gate,bits,bits,bits,h.2.band i j k a]
    simpa using congrArg dec e
  · intro i j a
    have e : enc (K:=K) (dec (z j)) = enc (!dec (z i)) := by
      rw [not_gate,bits,bits,h.2.bnot i j a]
    simpa using congrArg dec e
  · intro i j a
    simp only [Function.comp_apply,h.2.copy i j a]
  · intro i a
    simp [dec,h.2.one i a]
  · intro i a
    simp [dec,h.2.zero i a]

#print axioms valid
#print axioms accept
end Net

end
end FlowShop.Game.Projection
