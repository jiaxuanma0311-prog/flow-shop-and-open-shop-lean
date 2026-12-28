import JointShiftSize
import JointLocal
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Endpoints Joint.Orders
open Joint.Table Finset Real
noncomputable section
variable {I K U : Type} [Fintype K] {P L d : ℕ}

def coarse (c : Config) (j r : ℕ) : Bins (L*P) :=
  fun v => slower c r (remaining j v)

def Two (g : Generator (2^d) L P I U) (A : Finset (ℕ × ℕ)) (i : I) (B H : ℝ) :=
  let r := rounds g.c.β P
  let a := g.sample A i
  ∃ small : g.c.β ≤ 1/4,
    (∑ z, Occupancy.charge a z) ≤ B + J a small θ (scale a r) ∧
    readsJ a (coarse (L:=L) (P:=P) g.c g.j r) ≤ H

theorem two_suffice {B H : ℝ} (g : Generator (2^d) L P I U) (A : Finset (ℕ × ℕ))
    (sel : K → I) (idx : K → Fin (2^P.log2)) (inj : Function.Injective idx)
    (agree : ∀ k, g.index (sel k) = (idx k).val)
    (many : (P:ℝ)/4 ≤ Fintype.card K)
    (hp : 2 ≤ P) (hl : 1 ≤ L) (big : threshold 26 ≤ P)
    (cfg : g.c.β = β) (dep : g.d = d) (lab : g.label = Forest.index d)
    (estimates : ∀ k, Two g A (sel k) B H) : Local g A sel B H := by
  have small : g.c.β ≤ 1/4 := by rw [cfg]; norm_num [β]
  let s := Forest.cap g.c g.j
  let r := rounds g.c.β P
  let f := fun k => order (T:=L*P) d s (finer g.c r) g.j (idx k).val (fine_nest g.c r)
  let h := fun k => order (T:=L*P) d s (slower g.c r) g.j (idx k).val (slow_nest g.c r)
  refine ⟨small,r,fun k => (f k).tree,fun k => (h k).tree, fun k => (f k).complete,
    fun k => (h k).complete,fun k => (f k).more (h k) (comparison g.c r),
    fun k => (f k).ok,?_,?_,?_,?_⟩
  · intro k a
    obtain ⟨_,b,_⟩ := estimates k
    exact b
  · intro k a
    have hk : a.k = (idx k).val := agree k
    rw [(f k).formula,← hk]
    exact (exact_charge a lab dep (finer g.c r) _ (fun v => rfl)).ge
  · intro k
    let a := g.sample A (sel k)
    have hk : a.k = (idx k).val := agree k
    obtain ⟨_,_,c⟩ := estimates k
    rw [(h k).formula,← hk]
    exact (exact_charge a lab dep (slower g.c r)
      (coarse (L:=L) (P:=P) g.c g.j r) (fun _ => rfl)).le.trans c
  have pos : 0 < (2:ℕ)^d := by positivity
  have ps : 0 < s := positive _ _
  let p : Weights (2^d) (L*P) := refLaw A s
  have bound (z) : p z ≤ (13*(P:ℝ))*product s z := by
    have l := product_ratio A pos ps (le_trans (by decide) hp) hl g.enough z
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at l
  have extra := ahead (T:=L*P) g.c (b:=26) cfg r
  have avg := average idx inj p (ref_nn A pos ps) (ref_total A pos ps) ps (by positivity) bound
    (fine_nest _ _) extra f h
  refine (mul_le_mul_of_nonneg_left avg (Real.sqrt_nonneg _)).trans (le_trans ?_ many)
  unfold r
  rw [cfg]
  exact small_shift big
end
end SharpFlow.Advice.Eliminate.Traversal
