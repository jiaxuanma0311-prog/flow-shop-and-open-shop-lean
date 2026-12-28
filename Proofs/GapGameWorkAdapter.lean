import GapGameWorkBatch
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Batch
open Classical
noncomputable section
set_option exponentiation.threshold 4200
variable {M : Bundle} {T a A C k : ℕ} {P : Tight M T a}
    [DecidableEq M.X] (b : Batch P) (D : Decoder (length T a) T A C k (M.S × Bool))

abbrev scaleWidth (M : Bundle) := degree (Fintype.card (M.S × Bool)) 1
abbrev privateLength (P : Tight M T a) (D : Decoder (length T a) T A C k (M.S × Bool)) :=
  Fintype.card (Raw.Recode.Tape D.l (scaleWidth M) (M.S × Bool) (Option P.J))
abbrev guardedLength (P : Tight M T a) (D : Decoder (length T a) T A C k (M.S × Bool)) :=
  Fintype.card (Raw.Wires (privateLength P D) D.D.J (degree (length T a) A))

omit [DecidableEq M.X] in
theorem length_ok (ha : 225 ≤ a) (ht : 16 ≤ T)
    (dim : degree (length T a) A + 4 ≤ T) : guardedLength P D ≤ T^(a-3) := by
  have width := (Raw.standard_width (M.S × Bool)).trans (P.alphabet (by omega))
  have pin : Fintype.card (Option P.J) ≤ T^10 := by
    rw [Fintype.card_option,pow_succ]
    have e : 1 ≤ T^9 := Nat.pow_pos (by omega)
    exact le_trans (by have := P.pins; omega) (Nat.mul_le_mul_left _ ht)
  have size := Raw.Recode.size (l:=D.l) ht (P.alphabet (by omega)) pin width
  have high : T^4096 ≤ length T a := Nat.pow_le_pow_right (by omega) (by omega)
  exact shrink ha ht (Raw.count ht high dim D.qsmall D.short size)

theorem circuit (x : M.X) (i : P.Position x) (ρ : D.D.R) :
    Nonempty (Chip (guardedLength P D) (Raw.encoding D.D D.number) P.augmented
      ((b.call D x).1.1.dec i ρ)) := by
  obtain ⟨cap,valid⟩ := (Raw.rank D.D D.number)
  exact Raw.protect (Raw.Recode.convert P.augmented ((b.call D x).1.2 i ρ)).some cap valid

end
end FlowShop.Game.Projection.Bundle.Apply.Work.Batch
