import GapGameRepeat

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {n d : ℕ} [Field K]

/-- The input to this construction consists only of the base verifier and its
    projection wires. No repeated verification circuit or common readout is given. -/
structure LocalWires (K I J : Type) [Field K] where
  C : X → Circuit I
  o : I
  out : E → J → I
  decode : X → (I → K) → L
  encode : X → L → I → K
  read : (J → K) → S
  legal : ∀ x z, Valid (C x) o z → G.valid x (decode x z)
  lawful : ∀ x a, G.valid x a → Valid (C x) o (encode x a)
  trueOutput : ∀ e z, Valid (C (G.left e)) o z →
    read (z ∘ out e) = G.proj e (decode (G.left e) z)
  bits : S → J → K
  agrees : ∀ e a, G.valid (G.left e) a →
    encode (G.left e) a ∘ out e = bits (G.proj e a)

/-- A projection game presented by gates and the exposed output bits. -/
def wireGame (left : E → X) (right : E → Y) (onto : Function.Surjective right)
    (C : X → Circuit I) (o : I) (out : E → J → I) :
    Projection E X Y (I → K) (J → K) where
  left := left
  right := right
  valid x := Valid (C x) o
  proj e a := a ∘ out e
  onto := onto

def wireView (left : E → X) (right : E → Y) (onto : Function.Surjective right)
    (C : X → Circuit I) (o : I) (out : E → J → I) :
    (wireGame (K:=K) left right onto C o out).LocalWires K I J where
  C := C
  o := o
  out := out
  decode _ := id
  encode _ := id
  read := id
  legal _ _ h := h
  lawful _ _ h := h
  trueOutput _ _ _ := rfl
  bits := id
  agrees _ _ _ := rfl

namespace LocalWires

abbrev Tape (n d : ℕ) (I : Type) := Option (Fin n × Option (Fin d × Fin d) × I)
abbrev Readout (n d : ℕ) (I J : Type) := Option (Fin n × (J ⊕ Fin d × I))
def own (a : Fin n) (i : I) : Tape n d I := some (a,none,i)

variable {G} (B : G.LocalWires K I J) (p : G.Ports d)

/-- Constrain only the locally verified transcript in each repetition. -/
def circuit (d : ℕ) (x : Fin n → X) : Circuit (Tape n d I) where
  bit z := ∃ a i, z = own a i ∧ (B.C (x a)).bit i
  band z u v := ∃ a i j k, z = own a i ∧ u = own a j ∧ v = own a k ∧
    (B.C (x a)).band i j k
  bnot z u := ∃ a i j, z = own a i ∧ u = own a j ∧ (B.C (x a)).bnot i j
  copy z u := ∃ a i j, z = own a i ∧ u = own a j ∧ (B.C (x a)).copy i j
  one z := ∃ a i, z = own a i ∧ ((B.C (x a)).one i ∨ i = B.o)
  zero z := ∃ a i, z = own a i ∧ (B.C (x a)).zero i
  band_bits := by
    rintro _ _ _ ⟨a,i,j,k,rfl,rfl,rfl,h⟩
    obtain ⟨hi,hj,hk⟩ := (B.C (x a)).band_bits _ _ _ h
    exact ⟨⟨a,i,rfl,hi⟩,⟨a,j,rfl,hj⟩,⟨a,k,rfl,hk⟩⟩

theorem own_valid {x : Fin n → X} {z : Tape n d I → K}
    (h : Valid (B.circuit d x) none z) (a : Fin n) :
    Valid (B.C (x a)) B.o (z ∘ own a) := by
  exact ⟨h.2.one _ ⟨a,B.o,rfl,Or.inr rfl⟩,
    fun i hi => h.2.bit _ ⟨a,i,rfl,hi⟩,
    fun i j k hi => h.2.band _ _ _ ⟨a,i,j,k,rfl,rfl,rfl,hi⟩,
    fun i j hi => h.2.bnot _ _ ⟨a,i,j,rfl,rfl,hi⟩,
    fun i j hi => h.2.copy _ _ ⟨a,i,j,rfl,rfl,hi⟩,
    fun i hi => h.2.one _ ⟨a,i,rfl,Or.inl hi⟩,
    fun i hi => h.2.zero _ ⟨a,i,rfl,hi⟩⟩

theorem all_valid {x : Fin n → X} {z : Tape n d I → K} (h0 : z none = 1)
    (h : ∀ a, Valid (B.C (x a)) B.o (z ∘ own a)) :
    Valid (B.circuit d x) none z := by
  refine ⟨h0,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨a,i,rfl,hb⟩
    exact (h a).2.bit _ hb
  · rintro _ _ _ ⟨a,i,j,k,rfl,rfl,rfl,hb⟩
    exact (h a).2.band _ _ _ hb
  · rintro _ _ ⟨a,i,j,rfl,rfl,hb⟩
    exact (h a).2.bnot _ _ hb
  · rintro _ _ ⟨a,i,j,rfl,rfl,hb⟩
    exact (h a).2.copy _ _ hb
  · rintro _ ⟨a,i,rfl,hb|rfl⟩
    · exact (h a).2.one _ hb
    · exact (h a).1
  · rintro _ ⟨a,i,rfl,hb⟩
    exact (h a).2.zero _ hb

def index (e : Fin n → E) : Readout n d I J → Tape n d I
  | none => none
  | some (a,.inl j) => own a (B.out (e a) j)
  | some (a,.inr (q,i)) => if q = p.r (e a) then own a i
    else some (a,some (p.l (e a),q),i)

def joint (n : ℕ) (legal : ∀ x, ∃ a, G.valid x a) :
    (G.parallel n).Encoding K (Tape n d I) (Readout n d I J) where
  C := B.circuit d
  o := none
  idx := B.index p
  exposes := by
    rintro e _ ⟨a,i,rfl,_⟩
    exact ⟨some (a,.inr (p.r (e a),i)), by simp [index]⟩
  read _ z a := B.read (fun j => z (some (a,.inl j)))
  fallback x
    | none => 1
    | some (a,_,i) => B.encode (x a) (legal (x a)).choose i
  valid x := B.all_valid rfl (fun a => B.lawful _ _ (legal (x a)).choose_spec)
  decode x z a := B.decode (x a) (z ∘ own a)
  legal x _ h a := B.legal (x a) _ (B.own_valid h a)
  projection e _ h := funext fun a => B.trueOutput (e a) _ (B.own_valid h a)

end LocalWires

end
end FlowShop.Game.Projection
