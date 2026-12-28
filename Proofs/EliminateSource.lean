import EliminateCore
import EliminateGrowth
namespace SharpFlow.Advice.Eliminate.Sampling
noncomputable section
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

namespace Shape
theorem poly_body (α : ℕ) :
    ∃ c : ℕ, ∀ i (S : Shape i α), S.body.size ≤ (i+2)^c := by
  obtain ⟨c,hc⟩ := Poly.cost α
  exact ⟨c,fun i S => S.body_size.trans (hc i S)⟩

/-- The NAND gate bound includes rejection of ill-formed table strings
and treatment of ill-formed certificates. No verifier is supplied. -/
theorem verifier (α : ℕ) :
    ∃ c : ℕ, ∀ i (S : Shape i α), ∃ V : Net Port, V.size ≤ (i+2)^c ∧
      (∀ x w : Bits, x.length = S.bits → w.length = S.proofBits →
        V.run (read x w) = S.check x w) ∧
      (∀ x : Bits, x.length = S.bits →
        ((¬ ∃ w : Bits, w.length = S.proofBits ∧ V.run (read x w) = true) ↔
          S.clean x = true ∧ S.goodTable x)) := by
  have hb : Poly (α:=α) (fun _ S => S.body.size) := poly_body α
  have ha : Poly (α:=α) (fun _ S => S.bits) := ⟨2*α+1003,fun _ S => S.lengths.1⟩
  have ht : Poly (α:=α) (fun _ S => S.proofBits) := ⟨α+1004,fun _ S => S.lengths.2⟩
  have a := ha.add (Poly.const 1)
  have t := ht.add (Poly.const 1)
  obtain ⟨c,hc⟩ := ((hb.add ((Poly.const 9).mul (a.mul a))).add
    ((Poly.const 9).mul (t.mul t))).add (Poly.const 6)
  refine ⟨c,fun i S => ⟨S.guard S.body,?_,S.verified,?_⟩⟩
  · apply (S.guard_size _).trans
    rw [pow_two,pow_two]
    exact hc i S
  · intro x hx
    rw [← S.check_complete]
    apply not_congr
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    rw [S.verified x w hx hw]
end Shape

/-- Only the advised decision and the indexing of rows remain inputs.
The checker and all its gate bounds are derived above. -/
structure Source (α : ℕ) where
  row : ℕ → ℕ
  slots : ℕ → ℕ
  fits : ∀ m q, q ≤ m → row q < slots m
  shape : ∀ i, Shape i α
  decision : ℕ → Net Port

namespace Source
variable {α c : ℕ} (D : Source α)
def direct : Direct α where
  row := D.row
  slots := D.slots
  fits := D.fits
  shape := D.shape
  body := fun i => (D.shape i).body
  decision := D.decision
  core := fun i => (D.shape i).body_correct

structure Budget (c : ℕ) : Prop where
  slots : ∀ r q, q ≤ 2^r → D.slots q ≤ (r+2)^c
  decision : ∀ q, (D.decision q).size ≤ (q+2)^c

theorem inputs (B : D.Budget c) : ∃ k, D.direct.Inputs k := by
  obtain ⟨d,hd⟩ := Shape.poly_body α
  refine ⟨c+d,?_,?_,?_⟩
  · exact fun r q h => (B.slots _ _ h).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  · exact fun i => (hd i (D.shape i)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  · exact fun q => (B.decision q).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

variable {A : Algorithm} {cutoff L b h z C u d : ℕ}

/-- Counts NAND invocations and encoded input bits. Producing the
length-indexed circuits uniformly is a separate issue. -/
theorem traversal_to_cnf {j : Scale}
    (H : D.direct.Execution A cutoff L b h z C u d) (B : D.Budget c)
    (hu : 0 < u) (ratio : 6*u ≤ d)
    (quality : Guarantees A j L u (denominator h z (seedFactor C α) d)) :
    let s := D.direct.spec H hu ratio quality
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (D.direct.totalCharge s (D.row q))^k ≤ q) ∧
    ∃ B e, ∀ m n : ℕ, ∀ i j k : Cl n → Literal m,
      (decideCNF D.direct s i j k = true ↔ Satisfiable i j k) ∧
      cnfCharge D.direct s i j k ≤ B * (m+n+1)^(e:ℕ) := by
  obtain ⟨a,ha⟩ := D.inputs B
  obtain ⟨tiny,K,hK⟩ := D.direct.traversal_to_cnf H ha hu ratio quality
  exact ⟨tiny,K,2*degree (Direct.exponent α a)+2,hK⟩

end Source
end
end SharpFlow.Advice.Eliminate.Sampling
