import JointFamilyNew
namespace FlowShop.CurrentPaths.Joint.Family
open Finset Forest Records Records.Sample Table Kernel Real
open scoped Classical
noncomputable section
variable {Ω I U : Type} {L P J : ℕ}
    [Fintype Ω] [Fintype I] [Fintype U] [Nonempty I] [Nonempty U]

structure ProofData (path : Ω → Fin L → ℕ) (p d J P : ℕ) where
  split : I × U ≃ Ω
  gen : Generator J L P I U
  inserted : ∀ k u, (gen.raw k u).length ≤ L →
    (gen.raw k u).Sublist (List.ofFn (path (split (k,u))))
  short : ∀ k, (draw U).E (fun u => ((gen.raw k u).length:ℝ)) ≤ L*(3/10:ℝ)
  align : ∀ A : Finset (ℕ × ℕ), (∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ L*P) →
    ∀ k : Good A path split, gen.Alignment A k.val
  control : ∀ A : Finset (ℕ × ℕ), (∀ z ∈ A, z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ L*P) →
    (A.card:ℝ)/J < cap gen.c gen.j →
    (Fintype.card I:ℝ)/2 ≤ Fintype.card (Good A path split) →
    ∃ D : Scales (fun k : Good A path split => gen.sample A k.val) (refLaw A (cap gen.c gen.j)),
      (p:ℝ)*6 ≤ d*exp (-(20*(D.limit+log 2)))

theorem lemma3 {p d : ℕ} (path : Ω → Fin L → ℕ) (hj : 0 < J) (len : 0 < L)
    (hd : 0 < d) (num : 6*p ≤ d) (h : ProofData (I:=I) (U:=U) path p d J P) :
    SharpFlow.Window.PathBound path p d J P := by
  intro A hA pass
  let s := cap h.gen.c h.gen.j
  have sp : 0 < s := positive _ _
  have hj' : 0 < (J:ℝ) := by positivity
  have ls : (L:ℝ)/6 ≤ s := h.gen.enough
  have bound : (p:ℝ)*J*L ≤ (d:ℝ)*A.card := by
    by_cases big : s ≤ (A.card:ℝ)/J
    · have m : 6*(p:ℝ) ≤ d := by exact_mod_cast num
      have right := mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ (J:ℝ)*L)
      have mid := mul_le_mul_of_nonneg_left ((le_div_iff₀ hj').mp (ls.trans big))
        (Nat.cast_nonneg (α:=ℝ) d)
      linarith
    have manyK := many A path h.split pass
    have pos : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have ne : Nonempty (Good A path h.split) :=
      Fintype.card_pos_iff.mp (by exact_mod_cast (half_pos pos).trans_le manyK)
    obtain ⟨D,con⟩ := h.control A hA (lt_of_not_ge big) manyK
    have rangeT := fun z hz => (hA z hz).2
    let runs := fun k => h.gen.trial A path h.split len rangeT h.inserted h.short k
      (h.align A rangeT k)
    have low := lower hj sp ne runs D
    have val := (le_div_iff₀ hj').mp low
    have f : ((slots J (L*P) A).card:ℝ) ≤ A.card := by exact_mod_cast slot_count A
    have u := mul_le_mul_of_nonneg_right con (by positivity : 0 ≤ s * J)
    have v := mul_le_mul_of_nonneg_left ls (by positivity : 0 ≤ (p:ℝ)*6*J)
    have w := mul_le_mul_of_nonneg_left (val.trans f) (by positivity : 0 ≤ (d:ℝ))
    linarith
  exact_mod_cast bound

end
end FlowShop.CurrentPaths.Joint.Family
