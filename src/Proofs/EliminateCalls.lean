import EliminateCertified
import EliminateTraversal
import SeedExistGrowth

namespace SharpFlow.Advice
namespace Eliminate
namespace Sampling
open FlowShop.CurrentPaths
open Seed.Existence
open scoped Classical
noncomputable section
namespace Shape

variable {i α : ℕ} (S : Shape i α) (x : Bits)

/-- Each local record uses one table row and a single child seed. All
children may reuse that seed after row-dependent permutations. Inputs
describe pointwise lengths and fresh-symbol budgets, not the global mean. -/
inductive Calls (S : Shape i α) (x : Bits) : {U : Type} → (U → ℝ) → ℝ → ℕ → Prop where
  | leaf {U : Type} {f : U → ℝ} {B : ℝ} {d : ℕ}
      (nn : 0 ≤ B) (one : ∀ a, f a ≤ B) : Calls S x f B d
  | node {U V Q : Type} [Fintype V] [Nonempty V] [Fintype Q]
      {f : U → ℝ} {B : ℝ} {d : ℕ}
      (split : Rows (i+2) α × V ≃ U)
      (tests : Fin S.W → Seed.Program S.A Q) (init : Fin S.W → Q)
      (size : Fintype.card Q ≤ (i+2)^500)
      (budget : Fin S.W → ℝ) (child : Fin S.W → V → ℝ)
      (step : Rows (i+2) α → Fin S.W → Equiv.Perm V)
      (localCost : ∀ j, 0 ≤ budget j ∧ budget j ≤ B)
      (total : ∑ j, Seed.fresh (tests j) S.W (init j) * budget j ≤ B)
      (parts : ∀ r v, f (split (r,v)) ≤ ∑ j,
        Seed.onRow (tests j) (S.table x r) S.W (init j) * child j (step r j v))
      (children : ∀ j, Calls S x (child j) (budget j) d) :
      Calls S x f B (d+1)

set_option maxRecDepth 5000 in
theorem mean_length {U : Type} [fu : Fintype U] [nu : Nonempty U]
    {f : U → ℝ} {B : ℝ} {d : ℕ}
    (ok : S.goodTable x) (tree : Calls S x f B d) :
    Seed.mean f ≤ B*(1+(S.W:ℝ)*(1/((i+2:ℕ):ℝ)^110))^d := by
  induction tree generalizing fu nu with
  | leaf nn one =>
    refine (Seed.mean_mono one).trans ?_
    rw [Seed.mean_const]
    exact le_mul_of_one_le_right nn (one_le_pow₀ (by exact le_add_of_nonneg_right (by positivity)))
  | @node U V Q fv nv fq f B d split tests init sz budget child step localCost total parts children ih =>
    rw [mean_equiv split]
    rw [Seed.mean_product]
    refine le_trans (Seed.mean_mono fun r => Seed.mean_mono (fun v => parts r v)) ?_
    refine length_step_program (W:=S.W) (d:=d) (S:=B) (A:=S.A) (Q:=Q) (U:=V)
      (R:=Rows (i+2) α) (width:=(i+2)^500) (δ:=1/((i+2:ℕ):ℝ)^110) ?_
      (S.table x) ok tests init sz budget child (fun r j => step r j)
      (fun r j => (step r j).bijective) localCost total (fun j => ih j)
    exact one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)

open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample Joint.Table Joint.Kernel Real

variable {J : ℕ} {Ω : Type} (R : Traversal.Raw (i+2) J Ω)

/-- Conditions for turning generator calls into the estimates used by
the path argument. The entropy and kernel conditions remain separate. -/
structure Evidence (u d : ℕ) where
  depth : ∀ e he, (R.gen e he).d ≤ (i+2)^2
  budget : ∀ e he, Forest.cap (R.gen e he).c (R.gen e he).j ≤
    (Window.lengthAt (i+2) e:ℝ)/4
  calls : ∀ e he k, Calls S x (fun r => (((R.gen e he).raw k r).length:ℝ))
    (Forest.cap (R.gen e he).c (R.gen e he).j) (R.gen e he).d
  align : ∀ e he (A : Finset (ℕ × ℕ)), (∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ Window.lengthAt (i+2) e*(i+2)) →
      ∀ k : R.I, (R.gen e he).Alignment A k
  control : ∀ e he (A : Finset (ℕ × ℕ)),
      (∀ z ∈ A, z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt (i+2) e*(i+2)) →
      let g := R.gen e he
      (A.card:ℝ) / J < Forest.cap g.c g.j →
      (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split) →
      ∃ D : Scales (fun k : Good A (R.family.path e) R.split => g.sample A k.val)
        (refLaw A (Forest.cap g.c g.j)), (u:ℝ)*6 ≤ d*exp (-(20*(D.limit+log 2)))

def estimates {u d : ℕ} (ok : S.goodTable x) (v : S.Evidence x R u d) :
    R.Estimates u d where
  short := fun e he => short_from_growth _ (by omega) S.window (v.depth e he) (v.budget e he)
    (fun k => by rw [drawE]; exact S.mean_length x ok (v.calls e he k))
  align := v.align
  control := v.control

end Shape

end
end Sampling

end Eliminate
end SharpFlow.Advice

