import JointGreedy
import JointMix
namespace FlowShop.CurrentPaths.Joint
open Finset Forest Records Records.Sample Table Kernel
open scoped Classical
noncomputable section
namespace Family
variable {Ω I U : Type} {L P J : ℕ}
    [Fintype Ω] [Fintype I] [Fintype U] [Nonempty I] [Nonempty U]

/-- Splitting the real seed into its k component and the remaining bits. -/
def score (A : Finset (ℕ × ℕ)) (path : Ω → Fin L → ℕ) (split : I × U ≃ Ω)
    (k : I) := (draw U).E (fun u => if SharpFlow.Window.Reads (path (split (k,u))) A then 1 else 0)
abbrev Good (A : Finset (ℕ × ℕ)) (path : Ω → Fin L → ℕ) (split : I × U ≃ Ω) :=
  {k : I // 3/4 ≤ score A path split k}

omit [Nonempty I] in
theorem many (A : Finset (ℕ × ℕ)) (path : Ω → Fin L → ℕ) (split : I × U ≃ Ω)
    (pass : 7*Fintype.card Ω ≤ 8*(univ.filter (fun w =>
      SharpFlow.Window.Reads (path w) A)).card) :
    (Fintype.card I:ℝ)/2 ≤ Fintype.card (Good A path split) := by
  have upper (k) : score A path split k ≤ 1 := by
    unfold score
    rw [← (draw U).constE 1]
    apply Law.mono
    intro i
    dsimp only
    split <;> norm_num
  have full : 7/8 * (Fintype.card I:ℝ) ≤ ∑ k, score A path split k := by
    let f := fun w => if SharpFlow.Window.Reads (path w) A then (1:ℝ) else 0
    have eq : ∑ k, score A path split k = (∑ w, f w) / Fintype.card U := by
      rw [← Equiv.sum_comp split f,Fintype.sum_prod_type]
      simp [score,drawE,Seed.mean,f,div_eq_mul_inv,← sum_mul]
    rw [eq]
    have e : ∑ w, f w = ((univ.filter (fun w => SharpFlow.Window.Reads (path w) A)).card:ℝ) := by
      simp [f,← sum_filter]
    rw [e,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card U)]
    rw [← Fintype.card_congr split,Fintype.card_prod] at pass
    have v : (7:ℝ)*(Fintype.card I*Fintype.card U) ≤
        8*((univ.filter (fun w => SharpFlow.Window.Reads (path w) A)).card:ℝ) := by
      exact_mod_cast pass
    linarith
  have h := half_good (score A path split) upper full
  simpa [Good,Fintype.card_subtype,← sum_filter] using h

structure Generator (J L P : ℕ) (I U : Type) where
  c : Config
  block : ℕ → Bool
  d : ℕ
  j : ℕ
  index : I → ℕ
  label : Word → Fin J
  δ : ℝ
  dp : 0 < δ
  small : c.η ≤ δ^2/2
  err : ∀ k, tail d (j+index k)+d*δ ≤ 1/60
  enough : (L:ℝ)/6 ≤ cap c j
  raw : I → U → List ℕ

namespace Generator
variable (g : Generator J L P I U) (A : Finset (ℕ × ℕ))
def sample (k : I) : Sample (Fin J) (L*P) where
  cfg := g.c
  block := g.block
  j := g.j
  d := g.d
  k := g.index k
  step w := Greedy.step A (g.label w).val
  adv _ := Greedy.advances _ _
  start := 0
  label := g.label

/-- Check the actual computation against the tree syntax. The alignment
is a distributional equality, for arbitrary functions of the final time. -/
structure Alignment (k : I) where
  kernel : Tree g.c Word (cap g.c g.j) → K (L*P)
  impl : ∀ i, Implements (g.sample A k).step ((Forest.choose g.c g.block g.j g.d (g.index k) []).read i)
    (kernel ((Forest.choose g.c g.block g.j g.d (g.index k) []).read i))
  clock : ∀ f : Clock (L*P) → ℝ,
    (draw U).E (fun u => f (Greedy.run A (g.raw k u) 0)) =
    (Forest.choose g.c g.block g.j g.d (g.index k) []).E (fun tr => (kernel tr 0).E f)

omit [Fintype Ω] [Fintype I] [Nonempty I] in
def trial (path : Ω → Fin L → ℕ) (split : I × U ≃ Ω)
    (positive : 0 < L) (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ L*P)
    (inserted : ∀ k u, (g.raw k u).length ≤ L →
      (g.raw k u).Sublist (List.ofFn (path (split (k,u)))))
    (short : ∀ k, (draw U).E (fun u => ((g.raw k u).length:ℝ)) ≤ L*(3/10:ℝ))
    (k : Good A path split) (align : g.Alignment A k.val) :
    Run A (g.sample A k.val) where
  allowed x u h := (Greedy.valid _ _ _ h).2
  mono _ := Greedy.mono _ _
  g := align.kernel
  impl := align.impl
  δ := g.δ
  dp := g.dp
  small := g.small
  err := g.err _
  pass := by
    have e := Greedy.unadjusted A (draw U) (g.raw k.val)
      (fun u => path (split (k.val,u))) positive rangeT (inserted _) (short _) k.property
    exact e.trans_eq (align.clock (bit (L*P+1)))
end Generator
end Family
end
end FlowShop.CurrentPaths.Joint

