import UniformWorkQuoteGuard
import UniformWorkCheckBase
import UniformWorkSlice

namespace SharpFlow.Advice.Eliminate.UniformWork
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open Quote.Rational
variable {D : Class} {m : Native D} {f : Quote.Dense → Quote.Rational.Answer}

namespace Quoting

/-- The division operates on the two fields of one stored answer. -/
def quotient (g : W → W) (x : W) :=
  if validate x then
    let a := g x
    W.nat (a.fst.num / a.snd.num)
  else W.nat 0

theorem quotient_poly {g : W → W} (hg : m.poly g) : m.poly (quotient g) :=
  m.branch (validate_poly m)
    (m.compose hg (m.div (m.left m.identity) (m.right m.identity))) (m.const (.nat 0))

/-- Every encoded matrix is allowed. The hypothetical algorithm is
    used only on inputs passing all checks, including the one-long-job
    condition and the entry bound. -/
theorem quotient_exact {g : W → W}
    (hg : ∀ a M n, Quote.Shape M n a → 2 ≤ n → n ≤ M →
      Restricted (Quote.read a) M n →
      g (encDense a) = W.pair (W.nat (f a).numerator) (W.nat (f a).denominator))
    (pos : ∀ a M n, Quote.Shape M n a → 2 ≤ n → n ≤ M →
      Restricted (Quote.read a) M n → 0 < (f a).denominator)
    (a : Quote.Dense) :
    quotient g (encDense a) = W.nat (solver f a).1 := by
  unfold quotient solver
  dsimp only
  rw [validate_eq]
  by_cases h : (guard a).1 = true
  · obtain ⟨shape,lo,hi,strict⟩ := guard_ok.mp h
    have valid := pos _ _ _ shape lo hi strict
    simp only [h,↓reduceIte,hg _ _ _ shape lo hi strict,W.fst,W.snd,W.num,
      Answer.floor _ valid,Nat.floor_div_eq_div]
  · simp only [if_neg h]

/-- Clip the exponent to the number of explicit rows on arbitrary
    words, so a binary exponent cannot trigger excessive allocation. -/
def threshold (x : W) : ℕ :=
  let P := x.fst.num + 2
  let M := x.snd.list.length
  let n := (row x.snd 0).list.length
  1 * P^3 * ((n*M+1) * 4^min P M)

theorem threshold_poly (ops : CheckOps m) :
    m.poly fun x => W.nat (threshold x) := by
  have t := m.add (m.left m.identity) (m.const (.nat 2))
  have mat := m.right m.identity
  have n := m.len (row_poly (i:=fun _ => 0) mat (m.const (.nat 0)))
  have one := m.const (.nat 1)
  have base := m.add (m.mul n (m.len mat)) one
  have bound := slice_take mat t
  have power := check_power ops (m.const (.nat 4)) bound
  simp only [list_seq,List.length_take,W.num] at power
  simp only [threshold,pow_succ,pow_zero]
  exact m.mul (m.mul one (m.mul (m.mul (m.mul one t) t) t)) (m.mul base power)

def program (g : W → W) (d : ℕ) (x : W) : W :=
  W.bit (decide ((4*d*512^2)*(quotient g x.snd).num ≤ threshold x))

theorem program_poly (ops : CheckOps m) {g : W → W} (hg : m.poly g) (d : ℕ) :
    m.poly (program g d) := by
  have val := m.compose (m.right m.identity) (quotient_poly hg)
  have cmp := m.le (m.mul (m.const (.nat (4*d*512^2))) val) (threshold_poly ops)
  exact cmp

end Quoting

open Quoting

theorem quote_all (ops : CheckOps m) (hf : RationalProgram m f)
    (pos : ∀ a M n, Quote.Shape M n a → 2 ≤ n → n ≤ M →
      Restricted (Quote.read a) M n → 0 < (f a).denominator) (d : ℕ) :
    ∃ prog, m.poly prog ∧ ∀ a : Quote.Dense, ∀ i : ℕ, i+2 ≤ a.size →
      prog (.pair (.nat i) (encDense a)) =
        .bit (Quote.run (solver f) d (i+2) (columns a) a).1 := by
  obtain ⟨g,hg,eq⟩ := hf
  refine ⟨program g d,program_poly ops hg d,?_⟩
  intro a i hi
  simp only [program,threshold,W.fst,W.snd,quotient_exact eq pos a,W.num,
    enc_size,cols,min_eq_left hi,Quote.run,SharpFlow.volume]

theorem quote_program (ops : CheckOps m) (hf : RationalProgram m f)
    (pos : ∀ a M n, Quote.Shape M n a → 2 ≤ n → n ≤ M →
      Restricted (Quote.read a) M n → 0 < (f a).denominator) (d : ℕ) :
    ∃ prog, m.poly prog ∧ ∀ a M n i, Quote.Shape M n a → 2 ≤ n → n ≤ M →
      Restricted (Quote.read a) M n → i+2 ≤ n →
      prog (.pair (.nat i) (encDense a)) =
        .bit (Quote.run (solver f) d (i+2) n a).1 := by
  obtain ⟨prog,t,u⟩ := quote_all ops hf pos d
  refine ⟨prog,t,?_⟩
  intro a M n i shape lo hi _ level
  have h := u a i (by rw [shape.1];omega)
  rwa [columns_eq shape (by omega)] at h

#print axioms quote_program
end SharpFlow.Advice.Eliminate.UniformWork

