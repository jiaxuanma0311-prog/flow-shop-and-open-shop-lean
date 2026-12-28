import TailParamsMax
import TailParamsSize

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D : Class} {M : Native D}

namespace ArrayPlan

/-- Machine rows, job columns, binary numerator then binary denominator. -/
def table (m n : ℕ) (num den : Grid) : W := seq ((List.range m).map fun i =>
  seq ((List.range n).map fun j => .pair (.nat (num i j)) (.nat (den i j))))

theorem table_get {m n i j : ℕ} (num den : Grid) (hi : i < m) (hj : j < n) :
    get (table m n num den) i j = .pair (.nat (num i j)) (.nat (den i j)) := by
  simp [table,get,row,List.getElem?_eq_getElem,hi,hj]

def calculate (g : W → W) (s : W) := best (entries (.pair s (g s)))

theorem calculate_poly {g : W → W} (hg : M.poly g) : M.poly (calculate g) := by
  have h := M.compose (M.compose (M.pair M.identity hg) (entries_poly M)) (best_poly M)
  exact h

theorem completion {a : Quote.Dense} {m n : ℕ} {x : W}
    {start : ℕ → ℕ → ℝ} {C : ℝ} (shape : Quote.Shape m n a) (lo : 2 ≤ n) (hi : n ≤ m)
    (valid : RealTimes.Rectangular (Quote.read a) start m n C)
    (cells : ∀ i j, i < m → j < n → 0 < (get x i j).snd.num ∧ val (get x i j) = start i j) :
    let out := best (entries (.pair (encDense a) x))
    0 < out.snd.num ∧ Finishes (Quote.read a) start m n (val out) := by
  let w := W.pair (encDense a) x
  have entered (i j : ℕ) (u : i < m) (v : j < n) :
      finish w i j ∈ (entries w).list := (membership shape _).mpr ⟨i,j,u,v,rfl⟩
  have nonempty : (entries w).list ≠ [] :=
    List.ne_nil_of_mem (entered 0 0 (by omega) (by omega))
  have positive : ∀ y ∈ (entries w).list, 0 < y.snd.num := by
    intro y mem
    obtain ⟨i,j,u,v,rfl⟩ := (membership shape y).mp mem
    exact (cells i j u v).1
  have eq (i j : ℕ) (u : i < m) (v : j < n) :
      val (finish w i j) = start i j + Quote.read a i j := by
    exact (finish_val (a:=a) (cells i j u v).1).trans
      (congrArg (· + (Quote.read a i j : ℝ)) (cells i j u v).2)
  obtain ⟨mem,large⟩ := maximum (entries w) nonempty positive
  refine ⟨positive _ mem,⟨valid.nonneg,?_,valid.route,valid.mutex⟩,?_⟩
  · intro i j u v
    exact (eq i j u v).symm.trans_le (large _ (entered i j u v))
  · obtain ⟨i,j,u,v,h⟩ := (membership shape _).mp mem
    exact ⟨i,j,u,v,(eq i j u v).symm.trans (congrArg val h)⟩

theorem computed {a : Quote.Dense} {m n : ℕ} {g : W → W}
    {start : ℕ → ℕ → ℝ} {C : ℝ} {num den : Grid}
    (shape : Quote.Shape m n a) (lo : 2 ≤ n) (hi : n ≤ m)
    (valid : RealTimes.Rectangular (Quote.read a) start m n C)
    (arr : g (encDense a) = table m n num den)
    (correct : ∀ i j, i < m → j < n → 0 < den i j ∧ (num i j : ℝ)/den i j = start i j) :
    let f := measure (calculate g) a
    0 < f.denominator ∧ Finishes (Quote.read a) start m n ((f.numerator : ℝ)/f.denominator) := by
  apply completion (x:=g (encDense a)) shape lo hi valid
  intro i j u v
  rw [arr,table_get num den u v]
  exact correct i j u v

end ArrayPlan
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
