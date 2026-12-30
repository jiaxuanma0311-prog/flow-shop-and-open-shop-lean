import JointOrders
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Orders
open scoped Classical
noncomputable section
variable {P : ℕ} {B H : ℝ} {hp : 2 ≤ P} {R : Raw P (2^(D 26 P)) (Ω 26 P)}

def Pointwise (R : Raw P (2^(D 26 P)) (Ω 26 P)) (B H : ℝ) :=
  ∀ e (he : e < P) (A : Finset (ℕ × ℕ)),
    (∀ z ∈ A, z.1 < 2^(D 26 P) ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
    let g := R.gen e he
    (A.card:ℝ) / (↑(2^(D 26 P):ℕ):ℝ) < Forest.cap g.c g.j →
    ∀ k : Good A (R.family.path e) R.split, Two g A k.val B H

theorem Ready.orders (v : Ready (by decide : 2 ≤ 26) hp R)
    (big : Orders.threshold 26 ≤ P) (single : Pointwise R B H) : Comparisons R B H := by
  intro e he A ha g short many
  obtain ⟨num,h⟩ := v.idx
  have len := Fintype.card_congr num
  rw [Fintype.card_fin] at len
  have size : (P:ℝ)/4 ≤ Fintype.card (Good A (R.family.path e) R.split) := by
    have p : P < 2^(P.log2+1) := Nat.lt_log2_self
    rw [pow_succ,←len] at p
    have cast : (P:ℝ) < Fintype.card R.I * 2 := by exact_mod_cast p
    linarith
  exact two_suffice g A (fun k : Good A (R.family.path e) R.split => k.val)
    (fun k => num k.val) (fun _ _ eq => Subtype.ext (num.injective eq)) (fun k => h e he k.val)
    size hp (by unfold Window.lengthAt; exact Nat.one_le_pow _ _ (by decide)) big
    (by unfold g;rw [v.cfg];rfl) (v.depth e he) (v.label e he) (single e he A ha short)
end
end SharpFlow.Advice.Eliminate.Traversal
