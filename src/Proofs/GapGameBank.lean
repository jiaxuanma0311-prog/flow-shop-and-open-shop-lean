import GapGameQuery

namespace FlowShop.Game.Projection.Net

open Classical
noncomputable section

/-- A family of component circuits sharing designated interface bits.
    Only components active at this vertex are imposed. -/
structure Bank (E I C K : Type) where
  active : E → Prop
  addr : E → K
  disjoint : ∀ e f, active e → active f → addr e = addr f → e = f
  body : E → Net I
  flag : E → I
  wire : E → I → C → Prop

namespace Bank
variable {E I C K : Type} (B : Bank E I C K)
abbrev Tape (I C K : Type) := Option (C ⊕ K × I)

def loc (e : E) (i : I) : Tape I C K := some (.inr (B.addr e,i))
def shared (c : C) : Tape I C K := some (.inl c)

def circuit : Net (Tape I C K) where
  band x y z := ∃ e i j k, B.active e ∧ (B.body e).band i j k ∧
    x = B.loc e i ∧ y = B.loc e j ∧ z = B.loc e k
  bnot x y := ∃ e i j, B.active e ∧ (B.body e).bnot i j ∧
    x = B.loc e i ∧ y = B.loc e j
  copy x y := (∃ e i j, B.active e ∧ (B.body e).copy i j ∧
    x = B.loc e i ∧ y = B.loc e j) ∨ (∃ e i j, B.active e ∧ B.wire e i j ∧
    x = B.loc e i ∧ y = shared j)
  one x := ∃ e i, B.active e ∧ ((B.body e).one i ∨ i = B.flag e) ∧ x = B.loc e i
  zero x := ∃ e i, B.active e ∧ (B.body e).zero i ∧ x = B.loc e i

theorem component {v : Tape I C K → Bool} (h : B.circuit.Accept none v)
    {e : E} (a : B.active e) :
    (B.body e).Accept (B.flag e) (v ∘ B.loc e) ∧
    (∀ i j, B.wire e i j → v (B.loc e i) = v (shared j)) := by
  exact ⟨⟨h.one _ ⟨e,_,a,Or.inr rfl,rfl⟩,
    fun i j k p => h.band _ _ _ ⟨e,i,j,k,a,p,rfl,rfl,rfl⟩,
    fun i j p => h.bnot _ _ ⟨e,i,j,a,p,rfl,rfl⟩,
    fun i j p => h.copy _ _ (Or.inl ⟨e,i,j,a,p,rfl,rfl⟩),
    fun i p => h.one _ ⟨e,i,a,Or.inl p,rfl⟩,
    fun i p => h.zero _ ⟨e,i,a,p,rfl⟩⟩,
    fun i j p => (h.copy _ _ (Or.inr ⟨e,i,j,a,p,rfl,rfl⟩)).symm⟩

def assemble (s : C → Bool) (t : E → I → Bool) : Tape I C K → Bool
  | none => true
  | some (.inl c) => s c
  | some (.inr (k,i)) =>
      if h : ∃ e, B.active e ∧ B.addr e = k then t h.choose i else false

theorem lookup (s : C → Bool) (t : E → I → Bool) {e : E} (a : B.active e) (i : I) :
    B.assemble s t (B.loc e i) = t e i := by
  have h : ∃ j, B.active j ∧ B.addr j = B.addr e := ⟨e,a,rfl⟩
  rw [loc,assemble,dif_pos h,B.disjoint _ e h.choose_spec.1 a h.choose_spec.2]

theorem join {s : C → Bool} {t : E → I → Bool}
    (h : ∀ e, B.active e → (B.body e).Accept (B.flag e) (t e))
    (w : ∀ e, B.active e → ∀ i j, B.wire e i j → t e i = s j) :
    B.circuit.Accept none (B.assemble s t) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨e,i,j,k,a,p,rfl,rfl,rfl⟩
    simp only [B.lookup s t a,(h e a).band i j k p]
  · rintro _ _ ⟨e,i,j,a,p,rfl,rfl⟩
    rw [B.lookup s t a,B.lookup s t a,(h e a).bnot i j p]
  · rintro _ _ (⟨e,i,j,a,p,rfl,rfl⟩|⟨e,i,j,a,p,rfl,rfl⟩)
    · rw [B.lookup s t a,B.lookup s t a,(h e a).copy i j p]
    · rw [B.lookup s t a,w e a i j p]; rfl
  · rintro _ ⟨e,i,a,p,rfl⟩
    rw [B.lookup s t a]
    rcases p with p|rfl
    · exact (h e a).one _ p
    · exact (h e a).ok
  · rintro _ ⟨e,i,a,p,rfl⟩
    rw [B.lookup s t a,(h e a).zero i p]

#print axioms component
#print axioms join
end Bank
end
end FlowShop.Game.Projection.Net
