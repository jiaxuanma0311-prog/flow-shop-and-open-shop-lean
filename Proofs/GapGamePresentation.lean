import GapGameBoolean

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

/-- A Boolean presentation needs only equality of the sets of output
    tuples. There are no designated transcript or label selection functions. -/
structure Presentation (G : Projection E X Y L S) (I J : Type) where
  defaultLabel : Nonempty L
  net : X → Net I
  o : I
  wires : E → J → I
  bits : S ↪ (J → Bool)
  relation : ∀ x (t : E → J → Bool),
    (∃ v, (net x).Accept o v ∧ ∀ e, G.left e = x → v ∘ wires e = t e) ↔
    (∃ a, G.valid x a ∧ ∀ e, G.left e = x → bits (G.proj e a) = t e)

namespace Presentation
variable {G} (B : G.Presentation I J)

def label (x : X) (v : I → Bool) : L :=
  if h : (B.net x).Accept B.o v then
    ((B.relation x (fun e => v ∘ B.wires e)).mp ⟨v,h,fun _ _ => rfl⟩).choose
  else B.defaultLabel.some

theorem label_spec (x : X) (v : I → Bool) (h : (B.net x).Accept B.o v) :
    G.valid x (B.label x v) ∧
      ∀ e, G.left e = x → B.bits (G.proj e (B.label x v)) = v ∘ B.wires e := by
  rw [label,dif_pos h]
  exact ((B.relation x (fun e => v ∘ B.wires e)).mp ⟨v,h,fun _ _ => rfl⟩).choose_spec

def transcript (x : X) (a : L) : I → Bool :=
  if h : G.valid x a then
    ((B.relation x (fun e => B.bits (G.proj e a))).mpr ⟨a,h,fun _ _ => rfl⟩).choose
  else fun _ => false

theorem transcript_spec (x : X) (a : L) (h : G.valid x a) :
    (B.net x).Accept B.o (B.transcript x a) ∧
      ∀ e, G.left e = x → B.transcript x a ∘ B.wires e = B.bits (G.proj e a) := by
  rw [transcript,dif_pos h]
  exact ((B.relation x (fun e => B.bits (G.proj e a))).mpr ⟨a,h,fun _ _ => rfl⟩).choose_spec

def lift (K : Type) [Field K] [Nonempty S] : G.LocalWires K I J where
  C x := (B.net x).circuit
  o := B.o
  out := B.wires
  decode x z := B.label x (Net.dec ∘ z)
  encode x a := Net.enc ∘ B.transcript x a
  read z := Function.invFun B.bits (Net.dec ∘ z)
  legal x z h := (B.label_spec x _ ((B.net x).accept B.o h)).1
  lawful x a h := (B.net x).valid B.o (B.transcript_spec x a h).1
  trueOutput e z h := by
    have eq := (B.label_spec (G.left e) _ ((B.net _).accept B.o h)).2 e rfl
    change Function.invFun B.bits ((Net.dec ∘ z) ∘ B.wires e) = _
    rw [← eq]
    exact Function.leftInverse_invFun B.bits.injective _
  bits s := Net.enc ∘ B.bits s
  agrees e a h := by
    exact congrArg (fun f => Net.enc (K:=K) ∘ f) ((B.transcript_spec _ _ h).2 e rfl)

#print axioms lift
end Presentation

namespace Bundle
variable {M : Bundle} {P u b : ℕ} [Fact P.Prime]

structure BooleanSize (M : Bundle) (u b : ℕ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  net : M.game.Presentation I J
  tape : Fintype.card I ≤ (u^(32*b))^2
  index : Fintype.card J ≤ u^(32*b)

attribute [instance] BooleanSize.fi BooleanSize.fj

def BooleanSize.verifier (P : ℕ) [Fact P.Prime] (B : M.BooleanSize u b) : M.Verifier P u b where
  I := B.I
  J := B.J
  wires := B.net.lift (ZMod P)
  tape := B.tape
  index := B.index

#print axioms BooleanSize.verifier
end Bundle

end
end FlowShop.Game.Projection
