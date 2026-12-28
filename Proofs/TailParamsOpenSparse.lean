import TailParamsOpenZero

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting ArrayPlan
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D NP : Class} {M : Native D} {d : ℕ}

/-- No test is imposed on numerator or denominator entries at zero visits.
    The start-time specification and separation concern only positive visits. -/
def PositiveApprox (ρ : ℝ) (g : W → W) :=
  ∀ (d : ℕ) (Q : Array2 d), FiniteBalanced Q →
    ∀ T : ℝ, (T = 6 ∨ T = 8) → Current.Opt Q T →
    ∃ u v : Array2 d, g (codeDense (rows Q)) = starts u v ∧
      (∀ i j, 0 < Q i j → 0 < v i j) ∧ FiniteSchedule Q (ρ*T) (times u v)

theorem restore {ρ : ℝ} {g : W → W} (lo : 1 ≤ ρ) (alg : PositiveApprox ρ g) :
    ArrayApprox ρ (fun w => repair (.pair w (g w))) := by
  intro d Q b T hT opt
  have nonneg : 0 ≤ ρ*T := mul_nonneg (zero_le_one.trans lo)
    (by rcases hT with rfl|rfl <;> norm_num)
  obtain ⟨u,v,out,pos,good⟩ := alg d Q b T hT opt
  refine ⟨fill Q u 0,fill Q v 1,?_,?_,?_⟩
  · dsimp only
    rw [out,repair_ok]
  · intro i j
    rw [fill]
    split
    · exact Nat.one_pos
    · rename_i nz
      exact pos i j (Nat.pos_of_ne_zero nz)
  · have eq : times (fill Q u 0) (fill Q v 1) =
        fun i j => if Q i j = 0 then 0 else times u v i j := by
      funext i j
      by_cases h : Q i j = 0 <;> simp [times,fill,h]
    rw [eq]
    exact Current.restore_zero nonneg good

theorem native_positive_ratio (hard : ThreeSAT M.standard NP) (incl : D ⊆ NP)
    (sep : D ≠ NP) {ρ : ℝ} (lo : 1 ≤ ρ) (lt : ρ < 4/3) :
    ¬∃ g, M.poly g ∧ PositiveApprox ρ g := by
  rintro ⟨g,hg,alg⟩
  have pg := M.compose (M.pair M.identity hg) (repair_poly M)
  exact native_array_ratio (M:=M) hard incl sep lt ⟨_,pg,restore lo alg⟩

#print axioms native_positive_ratio

end
end SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
