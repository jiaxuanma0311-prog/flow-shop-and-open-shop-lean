import TerminalOpt

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop FlowShop.Compression FlowShop.Whole Closing Closing.FromSAT Traversal
open FlowShop.Game.Projection.Bundle.Apply
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

/-- The three scales in the paper. Logarithms here are to base two. -/
def score (s : Shop) : Scale → ℝ
  | .machines => Real.log s.m / Real.log 2
  | .lengths => (heights s).card
  | .variation => Real.log ((r s : ℝ) + 2) / Real.log 2

/-- The machine theorem asks for unbounded m. The two parameter bounds
    ask for unbounded values of the approximation scale itself. -/
def sizeAt (s : Shop) : Scale → ℝ
  | .machines => s.m
  | .lengths => (heights s).card
  | .variation => Real.log ((r s : ℝ) + 2) / Real.log 2

theorem conversion (s : Shop) (j : Scale) :
    score s j * Real.log 2 ≤ parameter s.m s.n s.p j ∧
    parameter s.m s.n s.p j ≤ sizeAt s j := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have one : Real.log 2 ≤ 1 := by
    linarith only [ Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  cases j with
  | machines =>
    have hm : (0:ℝ) < s.m := Nat.cast_pos.mpr s.pos
    simp only [score,parameter,sizeAt,div_mul_cancel₀ _ pos.ne',le_refl,true_and]
    exact (Real.log_le_sub_one_of_pos hm).trans (sub_le_self _ zero_le_one)
  | lengths =>
    simp only [score,sizeAt,levels,parameter,le_refl,and_true]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) one
  | variation =>
    simp only [score,parameter,sizeAt,exceptions,div_mul_cancel₀ _ pos.ne',le_refl,true_and]
    exact (le_div_iff₀ pos).mpr
      (mul_le_of_le_one_right (Real.log_nonneg (by
        have := Nat.cast_nonneg (α:=ℝ) (SharpFlow.variation s.p s.m s.n)
        linarith)) one)

/-- One feasible instance beyond every prescribed real threshold. -/
def Tail (A : Algorithm) (j : Scale) (c : ℝ) :=
  ∀ B : ℝ, ∃ s : Shop, 2 ≤ s.n ∧ s.n ≤ s.m ∧
    (∀ i, i < s.m → (∃! j, j < s.n ∧ 1 < s.p i j) ∧
      ∀ j, j < s.n → 1 ≤ s.p i j ∧ s.p i j ≤ (s.m^2 + 1)*s.m + 1) ∧
    B < sizeAt s j ∧
    RealTimes.Rectangular s.p (A.start s.m s.n s.p) s.m s.n (A.time s.m s.n s.p) ∧
    ∃ T : ℕ, 0 < T ∧ Opt s.m s.n s.p T ∧ c * score s j < A.time s.m s.n s.p / T

theorem tail_of_violation {A : Algorithm} {j : Scale} {c : ℝ}
    (feasible : Feasible A) (hc : 0 < c) (bad : ∀ N, Violation A j N c) :
    Tail A j (c * Real.log 2) := by
  intro B
  obtain ⟨N,lt⟩ := exists_nat_gt B
  obtain ⟨m,n,p,lo,hi,valid,large,T,pos,opt,worse⟩ := bad N
  let s : Shop := ⟨m,n,by omega,p⟩
  obtain ⟨left,right⟩ := conversion s j
  refine ⟨s,lo,hi,valid,lt.trans_le (large.trans right),feasible m n p lo hi valid,
    T,pos,opt,lt_of_le_of_lt ?_ worse⟩
  rw [mul_assoc,mul_comm (Real.log 2)]
  exact mul_le_mul_of_nonneg_left left hc.le

theorem constants (p : Parameters) : ∃ a z d, p.Fits a ∧ 1024*a ≤ z ∧
    Fits 501 100 d ∧ 0 < 1 / (Den p a z d : ℝ) := by
  obtain ⟨a,ok⟩ := p.choose
  obtain ⟨d,fit⟩ := denominator_exists 501 100
  refine ⟨a,1024*a,d,ok,le_rfl,fit,one_div_pos.mpr (Nat.cast_pos.mpr ?_)⟩
  exact positive_denominator _ _ _ _ (by have := fit.1; omega)

end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
