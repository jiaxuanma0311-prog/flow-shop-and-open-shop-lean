import GapGameBinary
namespace FlowShop.Game.Projection.Bundle
noncomputable section
variable {M : Bundle} {u b h : ℕ} (r : M.Input u b h)

/-- Binary outputs for the decoder suffice. Reserve three powers of
    the old scale for comparisons with all possible field digits. -/
structure SingleBinary where
  I : Type
  C : Type
  [fi : Fintype I]
  [fc : Fintype C]
  w : ℕ
  gate : Binary r I C w
  width : w+1 ≤ u^9
  queries : Fintype.card r.J ≤ (u^8)^(b-3)
  size : Fintype.card I ≤ (u^8)^(b-1)
  bits : Fintype.card C ≤ (u^8)^b
attribute [instance] SingleBinary.fi SingleBinary.fc

variable {r}

def SingleBinary.toSmall (D : SingleBinary r) (hu : 16 ≤ u) (hb : 225 ≤ b) :
    SmallCheck r where
  I := Binary.Area r D.I D.w
  C := D.C
  localCheck := D.gate.toCheck
  symbol := D.bits
  tape := by
    have pos : 0 < u := by omega
    have f : Fintype.card (ZMod r.q) ≤ u^9 := by
      rw [ZMod.card]
      exact SmallCheck.field hu r
    have dd : r.d+1 ≤ u^4 := by have := r.ds; omega
    have s : Fintype.card D.I ≤ u^(8*b-1) := by
      refine le_trans D.size ?_
      rw [←pow_mul]
      exact Nat.pow_le_pow_right pos (by omega)
    have neg : Fintype.card r.J * ((r.d+1) * D.w) ≤ u^(8*b-1) := by
      refine (Nat.mul_le_mul D.queries (Nat.mul_le_mul dd
        ((Nat.le_succ _).trans D.width))).trans ?_
      rw [←pow_mul,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right pos (by omega)
    have all : Fintype.card r.J * ((r.d+1) * (Fintype.card (ZMod r.q) * (D.w+1)))
        ≤ u^(8*b-1) := by
      refine (Nat.mul_le_mul D.queries (Nat.mul_le_mul dd (Nat.mul_le_mul f D.width))).trans ?_
      rw [←pow_mul,←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right pos (by omega)
    unfold Binary.Area
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [←pow_mul]
    calc
      _ ≤ u^(8*b-1)*3 := by omega
      _ ≤ u^(8*b-1)*u := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [←pow_succ,show 8*b-1+1=8*b by omega]

def OnBinary (b h : ℕ) := ∀ (M : Bundle) (u : ℕ), 16 ≤ u →
  M.Compact (u^8) b → M.game.LocalSizes (u^8) b →
  ∃ r : M.Input u b h, Nonempty (SingleBinary r)

theorem binary_checks (hb : 225 ≤ b) (source : OnBinary b h) :
    OnCompact b h := by
  intro M u hu A hl
  obtain ⟨r,⟨D⟩⟩ := source M u hu A hl
  exact ⟨r,⟨D.toSmall hu hb⟩⟩

#print axioms binary_checks
end
end FlowShop.Game.Projection.Bundle
