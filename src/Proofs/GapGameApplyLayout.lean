import GapGameApplyFormat
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
namespace Chip
variable {l q d : ℕ} {S K J U : Type}
  {input : U ↪ (Fin (d+1) → Bool)} {bits : S ↪ (Option K → Bool)}
  {g : (J → U) → Option S}

abbrev Layout (l : ℕ) (J K : Type) (d : ℕ) :=
  Option (Option (Fin l) ⊕ K ⊕ J × Fin (d+1) × Bool)

def raw (i : Fin l) : Layout l J K d := some (.inl (some i))
def low : Layout l J K d := some (.inl none)
def out (i : K) : Layout l J K d := some (.inr (.inl i))
def port (j : J) (i : Fin (d+1)) (b : Bool) : Layout l J K d :=
  some (.inr (.inr (j,i,b)))
def field (j : J) (i : Fin (d+1)) (v : ZMod q) : Layout l J K d :=
  if v = 1 then port j i true else if v = 0 then port j i false else low

variable (B : Chip l input bits g)

/-- The common slots depend only on the sizes. The private gate
    numbers and input/output pins may depend on the seed and edge. -/
def extend : Net (Layout l J K d) where
  band x y z := ∃ i j k, B.net.band i j k ∧ x = raw i ∧ y = raw j ∧ z = raw k
  bnot x y := (∃ i j, B.net.bnot i j ∧ x = raw i ∧ y = raw j) ∨
    ∃ j i, x = port j i true ∧ y = port j i false
  copy x y := (∃ i j, B.net.copy i j ∧ x = raw i ∧ y = raw j) ∨
    (∃ k, x = raw (B.write (some k)) ∧ y = out k) ∨
    ∃ j i, x = raw (B.read j i) ∧ y = port j i true
  one x := (∃ i, B.net.one i ∧ x = raw i) ∨ x = raw B.yes
  zero x := (∃ i, B.net.zero i ∧ x = raw i) ∨ x = low

def populate (w : Fin l → Bool) : Layout l J K d → Bool
  | none => true
  | some (.inl none) => false
  | some (.inl (some i)) => w i
  | some (.inr (.inl i)) => w (B.write (some i))
  | some (.inr (.inr (j,i,true))) => w (B.read j i)
  | some (.inr (.inr (j,i,false))) => !w (B.read j i)

theorem restrict {z} (hz : B.extend.Accept none z) :
    B.net.Accept B.yes (z ∘ raw) := by
  exact ⟨hz.one _ (.inr rfl),
    fun i j k e => hz.band _ _ _ ⟨i,j,k,e,rfl,rfl,rfl⟩,
    fun i j e => hz.bnot _ _ (.inl ⟨i,j,e,rfl,rfl⟩),
    fun i j e => hz.copy _ _ (.inl ⟨i,j,e,rfl,rfl⟩),
    fun i e => hz.one _ (.inl ⟨i,e,rfl⟩), fun i e => hz.zero _ (.inl ⟨i,e,rfl⟩)⟩

theorem realize {w} (h : B.net.Accept B.yes w) : B.extend.Accept none (B.populate w) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨i,j,k,e,rfl,rfl,rfl⟩
    exact h.band _ _ _ e
  · rintro _ _ (⟨i,j,e,rfl,rfl⟩|⟨j,i,rfl,rfl⟩)
    · exact h.bnot _ _ e
    · rfl
  · rintro _ _ (⟨i,j,e,rfl,rfl⟩|⟨k,rfl,rfl⟩|⟨j,i,rfl,rfl⟩)
    · exact h.copy _ _ e
    · rfl
    · rfl
  · rintro _ (⟨i,e,rfl⟩|rfl)
    · exact h.one _ e
    · exact h.ok
  · rintro _ (⟨i,e,rfl⟩|rfl)
    · exact h.zero _ e
    · rfl

theorem readout [Fact q.Prime] {z} (hz : B.extend.Accept none z)
    {s : S} {row : J → U} (hw : z ∘ raw ∘ B.write = bits s)
    (hr : ∀ j, z ∘ raw ∘ B.read j = input (row j)) :
    z ∘ out = (fun i => bits s (some i)) ∧
    ∀ j i (v : ZMod q), z (field j i v) = decide (v = digits input (row j) i) := by
  refine ⟨funext (fun i => (hz.copy _ _ (.inr (.inl ⟨i,rfl,rfl⟩))).trans
    (congrFun hw (some i))),?_⟩
  intro j i v
  have pos : z (port j i true) = input (row j) i :=
    (hz.copy _ _ (.inr (.inr ⟨j,i,rfl,rfl⟩))).trans (congrFun (hr j) i)
  have neg := hz.bnot _ _ (.inr ⟨j,i,rfl,rfl⟩)
  have off := hz.zero _ (.inr rfl)
  change _ = decide (v = bit (input (row j) i))
  by_cases h : v = 1
  · subst v
    cases e : input (row j) i <;> simp [field,pos,bit,e]
  by_cases e : v = 0
  · subst v
    cases a : input (row j) i <;> simp [field,pos,neg,bit,a]
  cases a : input (row j) i <;> simp [field,off,bit,h,e]

#print axioms readout
end Chip
end
end FlowShop.Game.Projection.Bundle.Apply

