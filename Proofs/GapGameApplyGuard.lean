import GapGameApplyFormat
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
namespace Raw
variable {l d : ℕ} {J S K U : Type}
  {input : U ↪ (Fin (d+1) → Bool)} {bits : S ↪ (K → Bool)}
  {g : (J → U) → Option S}

/-- A local Boolean circuit in the usual promise-domain convention.
    No constraint is imposed on non-codes. -/
structure Gate {S J K U : Type} {d : ℕ} (l : ℕ)
    (input : U ↪ (Fin (d+1) → Bool)) (answer : S ↪ (K → Bool))
    (g : (J → U) → Option S) where
  net : Net (Fin l)
  yes : Fin l
  read : J → Fin (d+1) → Fin l
  write : K → Fin l
  sound : ∀ z row, net.Accept yes z → (∀ j, z ∘ read j = input (row j)) →
    ∃ s, g row = some s ∧ z ∘ write = answer s
  complete : ∀ row s, g row = some s → ∃ z, net.Accept yes z ∧
    z ∘ write = answer s ∧ ∀ j, z ∘ read j = input (row j)

def same (x cap : Fin (d+1) → Bool) (k : Fin (d+2)) :=
  ∀ i : Fin (d+1), i.val < k.val → x i = cap i

/-- Ordinary unsigned binary representation, most significant bit first. -/
def leCode (x cap : Fin (d+1) → Bool) :=
  ∀ i : Fin (d+1), same x cap i.castSucc → x i = true → cap i = true

def Codes (input : U ↪ (Fin (d+1) → Bool)) (cap : Fin (d+1) → Bool) :=
  ∀ x, (∃ s, input s = x) ↔ leCode x cap

@[simp] theorem empty (x cap : Fin (d+1) → Bool) : same x cap 0 := by
  intro i h
  exact False.elim (Nat.not_lt_zero _ h)

theorem succ (x cap : Fin (d+1) → Bool) (i : Fin (d+1)) :
    same x cap i.succ ↔ same x cap i.castSucc ∧ x i = cap i := by
  refine ⟨fun h => ⟨fun j e => h j ((show j.val < i.val from e).trans (Nat.lt_succ_self _)),h i (Nat.lt_succ_self i.val)⟩,?_⟩
  rintro ⟨h,e⟩ j hj
  by_cases hi : i = j
  · subst j
    exact e
  change j.val < i.val+1 at hj
  exact h j (show j.val < i.val by omega)

abbrev Wires (l : ℕ) (J : Type) (d : ℕ) := Fin l ⊕ J × (Fin (d+1) ⊕ Fin (d+2))
def pin (i : Fin l) : Wires l J d := .inl i
def inv (j : J) (i : Fin (d+1)) : Wires l J d := .inr (j,.inl i)
def pos (j : J) (i : Fin (d+2)) : Wires l J d := .inr (j,.inr i)

variable (B : Gate l input bits g) (cap : Fin (d+1) → Bool)

def chooseBit (j : J) (i : Fin (d+1)) : Wires l J d :=
  if cap i then pin (B.read j i) else inv j i

/-- Track equality with the upper endpoint from left to right. At a
    zero endpoint bit, a still-equal prefix cannot cease to be equal. -/
def guard : Net (Wires l J d) where
  band x y z := (∃ i j k, B.net.band i j k ∧ x = pin i ∧ y = pin j ∧ z = pin k) ∨
    ∃ (j : J) (i : Fin (d+1)), x = pos j i.castSucc ∧ y = chooseBit B cap j i ∧ z = pos j i.succ
  bnot x y := (∃ i j, B.net.bnot i j ∧ x = pin i ∧ y = pin j) ∨
    ∃ j i, x = pin (B.read j i) ∧ y = inv j i
  copy x y := (∃ i j, B.net.copy i j ∧ x = pin i ∧ y = pin j) ∨
    ∃ j i, cap i = false ∧ x = pos j i.castSucc ∧ y = pos j i.succ
  one x := (∃ i, B.net.one i ∧ x = pin i) ∨ ∃ j, x = pos j 0
  zero x := ∃ i, B.net.zero i ∧ x = pin i

theorem matchBit {z} (hz : (guard B cap).Accept (pin B.yes) z)
    (j : J) (i : Fin (d+1)) :
    z (chooseBit B cap j i) = true ↔ z (pin (B.read j i)) = cap i := by
  have h := hz.bnot _ _ (.inr ⟨j,i,rfl,rfl⟩)
  cases e : cap i <;> simp [chooseBit,e,h]

theorem recover {z} (hz : (guard B cap).Accept (pin B.yes) z)
    (j : J) (i : Fin (d+2)) :
    z (pos j i) = true ↔ same (z ∘ pin ∘ B.read j) cap i := by
  induction i using Fin.induction with
  | zero => simp [hz.one _ (.inr ⟨j,rfl⟩)]
  | succ i ih =>
    rw [succ,hz.band _ _ _ (.inr ⟨j,i,rfl,rfl,rfl⟩),Bool.and_eq_true,ih,
      matchBit B cap hz]
    rfl

theorem validBit (validCode : Codes input cap)
    {z} (hz : (guard B cap).Accept (pin B.yes) z) (j : J) :
    ∃ s, input s = z ∘ pin ∘ B.read j := by
  apply (validCode _).mpr
  intro i hi hb
  apply Classical.byContradiction
  intro e
  have zero : cap i = false := Bool.eq_false_iff.mpr e
  have h := hz.copy _ _ (.inr ⟨j,i,zero,rfl,rfl⟩)
  have s := (recover B cap hz j i.succ).mp
    (h.trans ((recover B cap hz j i.castSucc).mpr hi))
  exact e (((succ _ _ i).mp s).2.symm.trans hb)

theorem extract (validCode : Codes input cap)
    {z} (hz : (guard B cap).Accept (pin B.yes) z) :
    ∃ row s, g row = some s ∧ z ∘ pin ∘ B.write = bits s ∧
      ∀ j, z ∘ pin ∘ B.read j = input (row j) := by
  choose row read using validBit B cap validCode hz
  have net : B.net.Accept B.yes (z ∘ pin) :=
    ⟨hz.ok,fun i j k e => hz.band _ _ _ (.inl ⟨i,j,k,e,rfl,rfl,rfl⟩),
     fun i j e => hz.bnot _ _ (.inl ⟨i,j,e,rfl,rfl⟩),
     fun i j e => hz.copy _ _ (.inl ⟨i,j,e,rfl,rfl⟩),
     fun i e => hz.one _ (.inl ⟨i,e,rfl⟩),fun i e => hz.zero _ ⟨i,e,rfl⟩⟩
  obtain ⟨s,h,w⟩ := B.sound _ row net (fun j => (read j).symm)
  exact ⟨row,s,h,w,fun j => (read j).symm⟩

#print axioms extract
end Raw
end
end FlowShop.Game.Projection.Bundle.Apply

