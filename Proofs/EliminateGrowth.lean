import EliminateSockets
namespace SharpFlow.Advice.Eliminate.Sampling
open FlowShop.CurrentPaths.Seed.Existence
open Build
noncomputable section

/-- The exponent depends only on the fixed alphabet exponent α.
In particular it is independent of the choice of shape at each i. -/
def Poly {α : ℕ} (f : ∀ i, Shape i α → ℕ) : Prop :=
  ∃ c : ℕ, ∀ i S, f i S ≤ (i+2)^c

namespace Poly
variable {α : ℕ} {f g : ∀ i, Shape i α → ℕ}

theorem const (a : ℕ) : Poly (α:=α) (fun _ _ => a) :=
  ⟨a,fun i _ => (Nat.lt_two_pow_self (n:=a)).le.trans
    (Nat.pow_le_pow_left (by omega) _)⟩

theorem add (h : Poly f) (w : Poly g) : Poly (α:=α) (fun i S => f i S + g i S) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := w
  refine ⟨a+b+1,fun i S => ?_⟩
  have t := (ha i S).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ b))
  have u := (hb i S).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ a))
  rw [pow_succ]
  exact le_trans (show f i S + g i S ≤ (i+2)^(a+b)*2 by omega) (Nat.mul_le_mul_left _ (by omega))

theorem mul (h : Poly f) (w : Poly g) : Poly (α:=α) (fun i S => f i S * g i S) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := w
  refine ⟨a+b,fun i S => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha i S) (hb i S)

theorem adder (h : Poly f) (w : Poly g) :
    Poly (α:=α) (fun i S => addCost (f i S) (g i S)) :=
  (h.add (const 1)).mul (((const 10).mul w).add (const 32))

theorem accum {k : ∀ i, Shape i α → ℕ} (h : Poly f) (w : Poly g) (hk : Poly k) :
    Poly (α:=α) (fun i S => sumCost (f i S) (g i S) (k i S)) :=
  hk.mul (h.mul (h.adder w))

theorem times (h : Poly f) (w : Poly g) :
    Poly (α:=α) (fun i S => mulCost (f i S) (g i S) (f i S)) :=
  h.mul (h.mul (h.adder w))

theorem cost (α : ℕ) : Poly (α:=α) (fun i S =>
    Build.Instance.charge (Fintype.card S.A) (Fintype.card (Shape.State i)) S.W (i+2)
      (Fintype.card (Rows (i+2) α)) (Shape.fetchCost i)) := by
  have a : Poly (α:=α) (fun _ S => Fintype.card S.A) := ⟨α,fun _ S => S.alphabet⟩
  have b : Poly (α:=α) (fun i _ => Fintype.card (Shape.State i)) := by
    exact ⟨500,fun _ _ => le_of_eq (Fintype.card_fin _)⟩
  have P : Poly (α:=α) (fun i _ => i+2) := ⟨1,fun _ _ => by simp⟩
  have W : Poly (α:=α) (fun _ S => S.W) := by
    refine ⟨2,fun i S => S.window.le.trans ?_⟩
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have j : Poly (α:=α) (fun i _ => Fintype.card (Rows (i+2) α)) := by
    refine ⟨α+1000+1,fun i _ => (rows_card (by omega : 2 ≤ i+2) α).2.le.trans ?_⟩
    rw [pow_succ _ (α+1000), Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have k := (const 6).add (b.mul (const 3))
  have l := ((((a.mul W).add (P.mul (const 110))).add (const 1)).add j).add (const 1)
  have d := l.accum ((k.add (b.mul (k.add (const 5)))).add (const 2)) a
  have r := ((b.mul l).mul ((k.add (const 0)).add (const 2))).add
    (W.mul ((b.mul l).mul d))
  have z := r.add (b.mul (k.add (const 5)))
  have u := l.accum z j
  have scaled := l.times (l.adder (l.times z))
  exact l.mul (((const 4).mul (scaled.add (l.times u))).add (const 12))

end Poly
end
end SharpFlow.Advice.Eliminate.Sampling
