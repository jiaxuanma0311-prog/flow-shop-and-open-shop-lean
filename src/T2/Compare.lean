import T2.SchedGap
import TailParamsExplicit
import UniformWorkQuote

namespace FinalT2
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold Closing UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option exponentiation.threshold 6000

variable {D NP : Class} {M : Native D} {b d P m n : ℕ}


def packet (P m n : ℕ) (p : Grid) : W :=
  W.pair (.nat P) (encDense (Quote.pack m n p))

/-- Bound the exponent on malformed inputs by the number of explicit rows. -/
def numerator (x : W) : ℕ :=
  let rows := x.snd.list.length
  let jobs := (row x.snd 0).list.length
  cutNumerator 1 x.fst.num (volume rows jobs (min x.fst.num rows))

theorem num_poly (ops : CheckOps M) : M.poly fun x => W.nat (numerator x) := by
  have t := M.left M.identity
  have mat := M.right M.identity
  have jobs := M.len (row_poly (i:=fun _ => 0) mat (M.const (.nat 0)))
  have one := M.const (.nat 1)
  have base := M.add (M.mul jobs (M.len mat)) one
  have power := check_power ops (M.const (.nat 4)) (slice_take mat t)
  simp only [list_seq,List.length_take,W.num] at power
  simp only [numerator,cutNumerator,windows,volume,pow_two]
  exact M.mul (M.mul (M.mul one (M.mul t t)) (M.div t (M.const (.nat (2^18)))))
    (M.mul base power)

def compareTime (g : W → W) (d : ℕ) (x : W) : W :=
  let out := ArrayPlan.calculate g x.snd
  .bit (decide (cutDenominator d * out.fst.num ≤ numerator x * out.snd.num))

theorem compare_poly (ops : CheckOps M) {g : W → W} (hg : M.poly g) (d : ℕ) :
    M.poly (compareTime g d) := by
  have ans := M.compose (M.right M.identity) (ArrayPlan.calculate_poly hg)
  exact M.le (M.mul (M.const (.nat (cutDenominator d))) (M.left ans))
    (M.mul (num_poly ops) (M.right ans))

theorem num_correct (p : Grid) (hm : 0 < m) (hp : P ≤ m) :
    numerator (packet P m n p) = cutNumerator 1 P (volume m n P) := by
  have h := Quote.pack_shape m n p
  simp only [numerator, packet, W.fst, W.snd, W.num,enc_size,cols,
    Quote.Rational.columns_eq h hm,h.1,min_eq_left hp]

def RealizesPlan (g : W → W) (start : Quote.Plan) :=
  ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
    Restricted (Quote.read a) m n →
    ∃ (num den : Grid) (C : ℝ), g (encDense a) = ArrayPlan.table m n num den ∧
      (∀ i j, i < m → j < n → 0 < den i j ∧ (num i j : ℝ)/den i j = start a i j) ∧
      RealTimes.Rectangular (Quote.read a) (start a) m n C

theorem compare_correct {start : Quote.Plan} {g : W → W} (spec : RealizesPlan g start)
    (d : ℕ) (r : Routes m n P) :
    ∃ C, Finishes r.matrix (start (Quote.pack m n r.matrix)) m n C ∧
      ((compareTime g d (packet P m n r.matrix)).ok = true ↔
        (cutDenominator d : ℝ) * C ≤ cutNumerator 1 P (volume m n P)) := by
  have v : Restricted r.matrix m n :=
    fun i hi => ⟨(r.restricted i hi).1,fun k _ => (r.restricted i hi).2 k⟩
  let a := Quote.pack m n r.matrix
  have t := Quote.cells m n r.matrix
  have h := Quote.pack_shape m n r.matrix
  have hm : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) r.hn) r.n_le
  obtain ⟨num,den,C,eq,fields,run⟩ := spec a m n h r.hn r.n_le (t.symm.restricted v)
  let out := ArrayPlan.calculate g (encDense a)
  have ok : 0 < out.snd.num ∧ Finishes (Quote.read a) (start a) m n
      ((out.fst.num : ℝ)/out.snd.num) := ArrayPlan.computed h r.hn r.n_le run eq fields
  obtain ⟨pos,feas,i,j,hi,hj,finish⟩ := ok
  refine ⟨_,⟨t.feasible feas,i,j,hi,hj,?_⟩,?_⟩
  · rw [← t i j hi hj]
    exact finish
  · have small := r.variation_bounds.1.trans r.variation_bounds.2
    have hp : P ≤ m := (Nat.lt_pow_self (by decide : 1 < 4) (n:=P)).le.trans small
    simp only [compareTime,W.ok,decide_eq_true_eq,num_correct _ hm hp]
    change cutDenominator d * out.fst.num ≤ _ * out.snd.num ↔ _
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<out.snd.num)]
    exact_mod_cast Iff.rfl

#print axioms compare_correct
#print axioms compare_poly
end
end FinalT2
