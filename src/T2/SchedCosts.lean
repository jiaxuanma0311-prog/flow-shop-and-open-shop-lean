import T2.SchedGap
namespace FinalT2
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open MatrixWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4500

/-- Resource bound for the compiled walks and actual matrix. Works with
either numbering of seeds. There is no algorithm or YES/NO premise. -/
theorem uniform_resources
    {t c b h z k q : ℕ} [Fact (t+1).Prime] {F : Formula} {x v : Bits}
    (g : Compact F x v k t b h z) (ports : g.M.game.Ports g.D)
    (legal : ∀ x, ∃ a, g.M.game.valid x a)
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
    [DecidableEq (Fin (4*z) → g.M.Y)]
    [DecidableEq (Fin (4*z) → g.M.E)] [DecidableEq Ω]
    (o : MatrixWork.Order g.game (g.enc ports legal) Ω)
    (H : Provider) (f : Family (t+1) Ω)
    (seed : Fintype.card Ω ≤ 2^(c*(t+1))) (prime : t+1 = Prime.row q+2) :
    let table := o.build H f
    let r := Compact.exponent h z c
    let P := t+1
    let n := table.count
    let m := table.choices.count
    let A := table.route.matrix
    (∀ m' j, m' < m → j < n → table.matrix[m']?.bind (fun row => row[j]?) = some (A m' j)) ∧
    4^P ≤ n ∧ n ≤ m ∧ m ≤ n*P^2*4^P ∧ m ≤ 2^((r+4)*P) ∧
    height A m n = P+1 ∧ (4^P ≤ variation A m n ∧ variation A m n ≤ m) ∧
    (∀ j, j < m → (∃! k, k < n ∧ 1 < A j k) ∧ ∀ k, 1 ≤ A j k ∧ A j k ≤ (m^2+1)*m+1) ∧
    table.fee ≤ 2^((30+15*(r+4))*P) ∧
    table.fee + o.graphs H ≤ (q+2)^(4*(30+15*(r+4))) + (q+2)^(1+power H (4*r+13)) := by
  intro table r P n m A
  have sizes := g.count ports legal seed
    (Z:=MatrixWork.Port) (U:=MatrixWork.Port) (Fintype.card_fin _) (Fintype.card_fin _)
  have jobsBound := table.size.le.trans sizes
  refine ⟨table.entry,jobs_lower table,table.route.n_le,table.choices.count_bounds.2,
    table.choices.machine_bound jobsBound,table.route.height_eq,table.route.variation_bounds,
    table.route.restricted,table.exponential jobsBound,
    Nat.add_le_add (table.polynomial jobsBound prime) ?_⟩
  rw [o.graphs_eq]
  exact walks_fee (T:=g.First ports legal)
    (Z:=MatrixWork.Port) (U:=MatrixWork.Port) (Ω:=Ω) g.game (g.enc ports legal) H sizes prime

#print axioms uniform_resources
end FinalT2
