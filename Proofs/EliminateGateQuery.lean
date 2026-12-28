import EliminateSource
namespace SharpFlow.Advice.Eliminate.Sampling
noncomputable section

namespace Shape
variable {i α : ℕ} (S : Shape i α)

def verifierNet := (S.guard S.body).rename (Advised.limit S.bits)
def badFormula := encode S.verifierNet S.proofBits

theorem verifierNet_run (x w : Bits) (hx : x.length = S.bits) (hw : w.length = S.proofBits) :
    S.verifierNet.run (read x w) = S.check x w := by
  rw [verifierNet,Net.run_rename,←hx,Advised.limit_read]
  exact S.verified x w hx hw

/-- An accepting certificate w has an extension consisting of one
fresh value per NAND. The prefix w is not replaced by another
certificate when passing to SAT. -/
theorem gates_for_certificate (x w : Bits) (hx : x.length = S.bits)
    (hw : w.length = S.proofBits) :
    (∃ z : Bits, z.length = S.verifierNet.size ∧ S.badFormula.sat x (w++z) = true) ↔
      S.check x w = true := by
  rw [← S.verifierNet_run x w hx hw,badFormula,encode,← hw]
  constructor
  · rintro ⟨z,_,hit⟩
    have h := lower_sound S.verifierNet (cap w.length) w.length x (w++z) hit
    rwa [cap_read] at h
  · intro hit
    apply lower_complete _ _ _ _ (cap_bound _)
    have v := cap_read x w []
    rw [List.append_nil] at v
    rwa [v]

theorem query_iff (x : Bits) (hx : x.length = S.bits) :
    (¬ ∃ z : Bits, z.length = S.proofBits + S.verifierNet.size ∧
      S.badFormula.sat x z = true) ↔ S.clean x = true ∧ S.goodTable x := by
  rw [badFormula,encode_correct,← S.check_complete]
  apply not_congr
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  rw [S.verifierNet_run x w hx hw]

def cells := S.bits + S.proofBits + (S.guard S.body).size

theorem formula_size :
    S.badFormula.code.length ≤ ((S.guard S.body).size + 1)*(3*(2*S.cells+3)+1) := by
  rw [badFormula,encode,verifierNet,lower_rename]
  apply lower_size
  · unfold cells
    omega
  · exact limit_bound (by unfold cells;omega) (by unfold cells;omega)

/-- Both the number of gates and the length of the query which encodes
them, including the input and certificate dimensions, are polynomial. -/
theorem query_poly (α : ℕ) :
    ∃ c : ℕ, ∀ i (S : Shape i α), S.badFormula.code.length +
      S.bits + S.proofBits + S.verifierNet.size ≤ (i+2)^c := by
  have hb : Poly (α:=α) (fun _ S => S.body.size) := poly_body α
  have ha : Poly (α:=α) (fun _ S => S.bits) := ⟨2*α+1003,fun _ S => S.lengths.1⟩
  have ht : Poly (α:=α) (fun _ S => S.proofBits) := ⟨α+1004,fun _ S => S.lengths.2⟩
  have a := ha.add (Poly.const 1)
  have t := ht.add (Poly.const 1)
  have g : Poly (α:=α) (fun _ S => (S.guard S.body).size) := by
    obtain ⟨c,hc⟩ := ((hb.add ((Poly.const 9).mul (a.mul a))).add
      ((Poly.const 9).mul (t.mul t))).add (Poly.const 6)
    refine ⟨c,fun i S => (S.guard_size _).trans ?_⟩
    rw [pow_two,pow_two]
    exact hc i S
  have len := (ha.add ht).add g
  have pins := ((Poly.const 2).mul len).add (Poly.const 3)
  have formula := (g.add (Poly.const 1)).mul (((Poly.const 3).mul pins).add (Poly.const 1))
  obtain ⟨c,hc⟩ := ((formula.add ha).add ht).add g
  refine ⟨c,fun i S => ?_⟩
  rw [verifierNet,Net.size_rename]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right S.formula_size _) _) _) (hc i S)

end Shape

theorem Source.formula_match {α : ℕ} (D : Source α) (i : ℕ) :
    (D.direct.table i).V = (D.shape i).verifierNet ∧
    encode (D.direct.table i).V (D.direct.table i).b = (D.shape i).badFormula :=
  ⟨rfl,rfl⟩

end
end SharpFlow.Advice.Eliminate.Sampling
