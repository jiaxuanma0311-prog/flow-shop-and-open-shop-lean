import GapGameApplyLayout
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
namespace Chip
variable {M : Bundle} {T a q l d : ℕ} {J U : Type}
  {P : Tight M T a} {input : U ↪ (Fin (d+1) → Bool)}
  {g : (J → U) → Option (M.S × Bool)}

theorem project [Fact q.Prime] (B : Chip l input P.augmented g)
    {z} (hz : B.extend.Accept none z) :
    ∃ row s, (g row).map Prod.fst = some s ∧ z ∘ out = P.net.bits s ∧
    ∀ j i (v : ZMod q), z (field j i v) = decide (v = digits input (row j) i) := by
  obtain ⟨row,⟨s,b⟩,e,w,r⟩ := B.sound _ (B.restrict hz)
  exact ⟨row,s,by rw [e];rfl,B.readout hz w r⟩

theorem supply [Fact q.Prime] (B : Chip l input P.augmented g)
    {row s} (h : (g row).map Prod.fst = some s) :
    ∃ z, B.extend.Accept none z ∧ z ∘ out = P.net.bits s ∧
      ∀ j i (v : ZMod q), z (field j i v) = decide (v = digits input (row j) i) := by
  obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨w,ok,sw,sr⟩ := B.complete row t e
  exact ⟨_,B.realize ok,B.readout (B.realize ok) (s:=t) (row:=row) sw sr⟩

theorem count [Fintype J] (ht : 16 ≤ T) (ha : 225 ≤ a)
    (hl : l ≤ T^(a-3)) (hj : Fintype.card J ≤ T^(a-3))
    (hd : d+1 ≤ T) (P : Tight M T a) :
    Fintype.card (Layout l J P.J d) ≤ T^a := by
  simp only [Layout,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool]
  have hs := P.pins.trans (Nat.pow_le_pow_right (by omega : 0 < T) (show 9 ≤ a-3 by omega))
  have left : T^(a-3) ≤ T^(a-3)*T := Nat.le_mul_of_pos_right _ (by omega)
  have one : 1 ≤ T^(a-3) := Nat.pow_pos (by omega)
  have pair : Fintype.card J * ((d+1)*2) ≤ T^(a-3)*T*2 := by
    rw [←mul_assoc];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hj hd)
  have high : T^(a-3)*T*16 ≤ T^a := by
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [←pow_succ,←pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

#print axioms project
#print axioms supply
#print axioms count
end Chip
end
end FlowShop.Game.Projection.Bundle.Apply

