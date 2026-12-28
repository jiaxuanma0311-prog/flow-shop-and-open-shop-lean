import GapGameWorkExpenseStream
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000

variable {M : Bundle} {T a A C k B : ℕ} {P : Tight M T a} {x : M.X}
    (s : Source M T a) (D : Decoder (length T a) T A C k (Alphabet M)) (q : Physical D)

theorem fits {j : ℕ} (ht : 16 ≤ T) (sz : length T a ≤ B) (hj : j ≤ 30*a) :
    T^j ≤ B :=
  (Nat.pow_le_pow_right (show 0 < T by omega) hj).trans sz

theorem nand_le (t : Table P x (Field M)) (ht : 16 ≤ T) (ha : 225 ≤ a)
    (sz : length T a ≤ B) : nand t ≤ 5*B^2 := by
  classical
  have pos : 1 ≤ B := (Nat.pow_pos (by omega : 0 < T) : 0 < T^(30*a)).trans_le sz
  have pts := t.points.size.le.trans ((P.coords x (by omega)).trans (fits ht sz (by omega)))
  have pins := t.old.size.le.trans (P.pins.trans (fits ht sz (by omega)))
  have slots := t.slots.size.le.trans
    ((P.toCompact.records x ht (by omega)).trans (fits ht sz (by omega)))
  have copy := Nat.mul_le_mul pts (Nat.mul_le_mul_left 2 pins)
  have tests := (t.slots.sum_bound (operands t) (operands_le t)).trans (Nat.mul_le_mul_right 3 slots)
  refine (Nat.add_le_add copy tests).trans ?_
  have bb : B ≤ B^2 := Nat.le_self_pow (by decide) _
  calc
    B*(2*B) + B*3 ≤ B*(2*B)+B^2*3 := Nat.add_le_add_left (Nat.mul_le_mul_right _ bb) _
    _ = 5*B^2 := by ring

theorem calls (ht : 16 ≤ T) (ha : 225 ≤ a) (edges : Fintype.card M.E ≤ B)
    (sz : length T a ≤ B) :
    lookups s D q ≤ 5*B^3 := by
  letI := s.eqX
  have left := s.state.order.X.size.le.trans ((left_cap s.state.cover).trans edges)
  exact (s.state.order.X.sum_bound _
    (fun x => nand_le ((s.prepare q).table x) ht ha sz)).trans
    ((Nat.mul_le_mul_right _ left).trans (le_of_eq (by ring)))

theorem chip_count (ht : 16 ≤ T) (edges : Fintype.card M.E ≤ B)
    (sz : length T a ≤ B) (proof : (length T a)^A ≤ B) :
    chips s D ≤ B^3 := by
  have rand := D.seed.size.le.trans (D.D.random.trans proof)
  have tape := s.state.I.size.le.trans (s.state.P.tape.trans (fits ht sz (by omega)))
  exact (Nat.mul_le_mul (s.state.order.E.size.le.trans edges) (Nat.mul_le_mul tape rand)).trans
    (le_of_eq (by ring))

theorem access_count (ht : 16 ≤ T) (ha : 225 ≤ a) (edges : Fintype.card M.E ≤ B)
    (sz : length T a ≤ B) (proof : (length T a)^A ≤ B) :
    requests D (stream s D q) ≤ 8*B^5 := by
  have used := calls s D q ht ha edges sz
  have tests := chip_count s D ht edges sz proof
  have symbols : marked M ≤ B := (s.state.P.alphabet (by omega)).trans (fits ht sz (by omega))
  have bits : columns M ≤ B := (Raw.standard_width (Alphabet M)).trans symbols
  have width : degree (length T a) A + 1 ≤ B :=
    (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le
      (show (length T a)^A ≠ 0 by
        have e := D.D.alphabet
        have p : 0 < Fintype.card D.D.S := Fintype.card_pos
        omega))).trans_le proof
  rw [counts]
  refine (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add used tests)
    (Nat.mul_le_mul symbols bits)) (Nat.add_le_add
      (Nat.mul_le_mul (D.D.alphabet.trans proof) width)
      (Nat.mul_le_mul tests width))).trans ?_
  have pos : 0 < B := (Fintype.card_pos (α:=Alphabet M)).trans_le symbols
  have b₂ : B^2 ≤ B^5 := Nat.pow_le_pow_right pos (by decide)
  have b₄ : B^4 ≤ B^5 := Nat.pow_le_pow_right pos (by decide)
  calc
    _ = 6*B^5 + (B^2 + B^4) := by ring
    _ ≤ 8*B^5 := by omega

theorem cost_bound (ht : 16 ≤ T) (ha : 225 ≤ a) (edges : Fintype.card M.E ≤ B)
    (sz : length T a ≤ B) (proof : (length T a)^A ≤ B) :
    (pay s D (stream s D q)).cost ≤ 102*B^6 := by
  have size : marked M ≤ B := (s.state.P.alphabet (by omega)).trans (fits ht sz (by omega))
  have pos : 0 < B := (Fintype.card_pos (α:=Alphabet M)).trans_le size
  have count := access_count s D q ht ha edges sz proof
  have left : 7*(marked M)^3 ≤ 7*B^6 :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left size _).trans (Nat.pow_le_pow_right pos (by decide)))
  have right : 7*((length T a)^A)^3 ≤ 7*B^6 :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left proof _).trans (Nat.pow_le_pow_right pos (by decide)))
  have service := Nat.mul_le_mul (show 4*marked M+7 ≤ 11*B by omega) count
  exact (paid s D q _).trans
    ((Nat.add_le_add (Nat.add_le_add left right) service).trans (le_of_eq (by ring)))

#print axioms cost_bound
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
