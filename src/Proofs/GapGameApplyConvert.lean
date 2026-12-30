import GapGameApplyRecode
namespace FlowShop.Game.Projection.Bundle.Apply.Raw.Recode
open Classical
noncomputable section
variable {l c d : ℕ} {J S K U : Type} [Fintype S] [Fintype K]
    {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {g : (J → U) → Option S}

theorem convert (bits : S ↪ (K → Bool)) (B : Gate l input code g) :
    Nonempty (Gate (Fintype.card (Tape l c S K)) input bits g) := by
  let f := Fintype.equivFin (Tape l c S K)
  refine ⟨{ net := rename f (net bits B), yes := f (old B.yes)
            read := fun j => f ∘ old ∘ B.read j
            write := f ∘ answer
            sound := ?_, complete := ?_ }⟩
  · intro z row hh hr
    have h := (renamed f _ _ z).mp hh
    have good : B.net.Accept B.yes (z ∘ f ∘ old) :=
      ⟨h.ok,fun i j k e => h.band _ _ _ (.inl ⟨i,j,k,e,rfl,rfl,rfl⟩),
       fun i j e => h.bnot _ _ (.inl ⟨i,j,e,rfl,rfl⟩),
       fun i j e => h.copy _ _ ⟨i,j,e,rfl,rfl⟩,
       fun i e => h.one _ (.inl ⟨i,e,rfl⟩),fun i e => h.zero _ (.inl ⟨i,e,rfl⟩)⟩
    obtain ⟨s,hs,out⟩ := B.sound _ row good hr
    exact ⟨s,hs,read bits B h out⟩
  · intro row s hs
    obtain ⟨v,h,w,r⟩ := B.complete row s hs
    let z := fill bits B v s ∘ f.symm
    have e : z ∘ f = fill bits B v s := by ext; simp [z]
    refine ⟨z,(renamed f _ _ z).mpr (e.symm ▸ supply bits B h w),?_,?_⟩
    · change (z ∘ f) ∘ answer = _
      rw [e]; rfl
    · intro j
      change (z ∘ f) ∘ old ∘ B.read j = _
      rw [e]; exact r j

theorem size {T : ℕ} (ht : 16 ≤ T)
    (hs : Fintype.card S ≤ T^10) (hk : Fintype.card K ≤ T^10) (hc : c+1 ≤ T^10) :
    Fintype.card (Tape l c S K) ≤ l + T^24 := by
  simp only [Tape,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have pos : 1 ≤ T^10 := Nat.pow_pos (by omega)
  have m : Fintype.card S * (c+2) ≤ T^20 * 2 := by
    refine (Nat.mul_le_mul hs (show c+2 ≤ T^10 * 2 by omega)).trans ?_
    rw [←mul_assoc,←pow_add]
  have t : T^10 ≤ T^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have high : T^20 * 16 ≤ T^24 :=
    (Nat.mul_le_mul_left _ ht).trans (by rw [←pow_succ];exact Nat.pow_le_pow_right (by omega) (by decide))
  omega

#print axioms convert
#print axioms size
end
end FlowShop.Game.Projection.Bundle.Apply.Raw.Recode

