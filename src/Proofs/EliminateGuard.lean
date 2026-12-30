import EliminateOneHot

namespace SharpFlow.Advice.Eliminate.Sampling
noncomputable section
namespace Circuit
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]

theorem oneHot_poly (pin : ℕ → Port) :
    (oneHot X Y pin).size ≤ 9 * (Fintype.card X * Fintype.card Y + 1)^2 := by
  by_cases ex : Fintype.card X = 0
  · exact (oneHot_size pin).trans (by simp [ex])
  have hx : 1 ≤ Fintype.card X := by omega
  have hy : 1 ≤ Fintype.card Y := Fintype.card_pos
  have hx' := Nat.le_mul_of_pos_right (Fintype.card X) hy
  have hy' := Nat.le_mul_of_pos_left (Fintype.card Y) hx
  have hmul := Nat.mul_le_mul_left (Fintype.card X * Fintype.card Y) hy'
  apply (oneHot_size pin).trans
  nlinarith only [hx',hmul,Nat.zero_le (Fintype.card X * Fintype.card Y)]

end Circuit

namespace Shape
variable {i b : ℕ} (S : Shape i b)

def guard (body : Net Port) : Net Port :=
  (Circuit.oneHot S.Addr S.A Port.key).neg.disj
    ((Circuit.oneHot S.Field (State i × Bool) Port.bit).conj body)

theorem guard_size (body : Net Port) :
    (S.guard body).size ≤ body.size + 9*(S.bits+1)^2 + 9*(S.proofBits+1)^2 + 6 := by
  have ha := Circuit.oneHot_poly (X:=S.Addr) (Y:=S.A) Port.key
  have hw := Circuit.oneHot_poly (X:=S.Field) (Y:=State i × Bool) Port.bit
  simp only [guard,Net.size_disj,Net.size_neg,Net.size_conj,bits,proofBits]
  omega

def Core (body : Net Port) : Prop :=
  ∀ x w : Bits, S.clean x = true → S.legal w = true →
    body.run (read x w) = DP.compare (i+2) (S.parsed x) (S.description w)

theorem guard_correct {body : Net Port} (ok : S.Core body) (x w : Bits)
    (hx : x.length = S.bits) (hw : w.length = S.proofBits) :
    (S.guard body).run (read x w) = S.check x w := by
  have eq₁ : (Circuit.oneHot S.Addr S.A Port.key).run (read x w) = S.clean x :=
    Circuit.oneHot_eval _ _ _ _ (fun _ => rfl) hx
  have eq₂ : (Circuit.oneHot S.Field (State i × Bool) Port.bit).run (read x w) = S.legal w :=
    Circuit.oneHot_eval _ _ _ _ (fun _ => rfl) hw
  rw [guard,Net.disj_eval,Net.conj_eval,Net.neg_eval,eq₁,eq₂,check]
  cases ha : S.clean x <;> cases hb : S.legal w <;> simp
  exact ok x w ha hb

def test (body : Net Port) : Test := ⟨S.guard body,S.bits,S.proofBits⟩

theorem sound {body : Net Port} (ok : S.Core body) (x : Bits) :
    (S.test body).good x ↔ x.length = S.bits ∧ S.clean x = true ∧ S.goodTable x := by
  simp only [test,Test.good]
  apply and_congr_right
  intro hx
  rw [← check_complete]
  apply not_congr
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  rw [guard_correct S ok x w hx hw]

theorem selected {body : Net Port} (ok : S.Core body)
    (D : (S.test body).First) (E : (S.test body).Second D) :
    let x := (S.test body).choose D E
    x.length = S.bits ∧ S.clean x = true ∧ S.goodTable x := by
  apply (S.sound ok _).mp
  apply Test.choose_correct
  obtain ⟨x,hx⟩ := S.encoded_good
  exact ⟨x,(S.sound ok x).mpr hx⟩

end Shape
end
end SharpFlow.Advice.Eliminate.Sampling


