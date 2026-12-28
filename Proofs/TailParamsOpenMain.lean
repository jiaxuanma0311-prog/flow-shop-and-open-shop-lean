import TailParamsOpenArray

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting ArrayPlan
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D NP : Class} {M : Native D} {d : ℕ}

/-- Recover the exact makespan of this table. Even though the hypothesis
    contains only a deadline, the returned maximum is attained. -/
theorem priced (Q u v : Array2 d) (pos : 0 < d) (den : ∀ i j, 0 < v i j)
    {C : ℝ} (good : Current.Schedule Q C (times u v)) :
    let y := best (entries (tape Q u v))
    0 < y.snd.num ∧ Current.Schedule Q (val y) (times u v) ∧
    (∃ i j, times u v i j + Q i j = val y) ∧ val y ≤ C := by
  let w := entries (tape Q u v)
  have entered (i j : Fin d) : ArrayPlan.finish (tape Q u v) i j ∈ w.list :=
    (member Q u v _).mpr ⟨i,j,rfl⟩
  have ne : w.list ≠ [] := List.ne_nil_of_mem (entered ⟨0,pos⟩ ⟨0,pos⟩)
  have positive : ∀ y ∈ w.list, 0 < y.snd.num := by
    intro y m
    obtain ⟨i,j,rfl⟩ := (member Q u v y).mp m
    exact (finish_eq Q u v i j (den i j)).1
  obtain ⟨mem,high⟩ := ArrayPlan.maximum w ne positive
  obtain ⟨i,j,e⟩ := (member Q u v _).mp mem
  have a := (finish_eq Q u v i j (den i j)).2.symm.trans (congrArg val e)
  refine ⟨positive _ mem,⟨good.nonnegative,?_,good.disjoint⟩,⟨i,j,a⟩,a.symm.trans_le (good.finish i j)⟩
  intro x y
  exact (finish_eq Q u v x y (den x y)).2.symm.trans_le (high _ (entered x y))

/-- The assumed algorithm only returns the array. It is required to
    meet its ratio only on balanced instances in the (6,8) promise. -/
def ArrayApprox (ρ : ℝ) (g : W → W) :=
  ∀ (d : ℕ) (Q : Array2 d), FiniteBalanced Q →
    ∀ T : ℝ, (T = 6 ∨ T = 8) → Current.Opt Q T →
    ∃ u v : Array2 d, g (codeDense (rows Q)) = starts u v ∧ (∀ i j, 0 < v i j) ∧
      Current.Schedule Q (ρ*T) (times u v)

def objective (g : W → W) (s : W) := ArrayPlan.emit (calculate g s)

theorem objective_poly {g : W → W} (hg : M.poly g) : M.poly (objective g) := by
  have h := M.compose (calculate_poly hg) (emit_poly M)
  exact h

theorem to_ratio {g : W → W} {ρ : ℝ} (alg : ArrayApprox ρ g) :
    approx ρ (objective g) := by
  intro d Q bal T bound opt
  obtain ⟨u,v,code,den,run⟩ := alg d Q bal T bound opt
  let y := best (entries (tape Q u v))
  obtain ⟨p,good,_,within⟩ := priced Q u v bal.positive den run
  refine ⟨y.fst.num,y.snd.num,?_,p,⟨_,good⟩,within⟩
  rw [objective,calculate,code,←dense_code]
  rfl

theorem native_array_ratio (hard : ThreeSAT M.standard NP) (incl : D ⊆ NP)
    (sep : D ≠ NP) {ρ : ℝ} (lt : ρ < 4/3) : ¬∃ g, M.poly g ∧ ArrayApprox ρ g := by
  rintro ⟨g,hg,alg⟩
  exact native_ratio (m:=M) hard incl sep lt ⟨_,objective_poly hg,to_ratio alg⟩

#print axioms native_array_ratio

end
end SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
