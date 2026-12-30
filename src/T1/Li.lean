import T1.Columns
import T1.Fee

namespace FinalT1
open Finset
noncomputable section

abbrev Row := ℕ × ℕ × ℕ × ℤ
abbrev Col := ℕ × ℕ

/-- A label represents one coordinate. Only labels actually present are passed. -/
structure Call where
  sign : Col → Bool
  ops : ℕ
  bits : ℕ

def Small (w : ℕ) (x : ℝ) := ∃ u v : ℕ, 0 < v ∧ u < 2^w ∧ v < 2^w ∧ x = u / (v:ℝ)

/-- External input, Li 2609.30044v1, Theorem 1.1, Section 2, Proposition 11.4.
    Fixed attainable exponent chosen in the stated open interval. The real RAM
    and exact rational implementation have separate charges. The bit bound
    is only used for nonnegative rational matrices, with explicit encodings. -/
structure Li where
  ω : ℝ
  M : ℝ
  C : ℕ
  d : ℕ
  lo : 2 < ω
  hi : ω < 593/250
  pos : 0 ≤ M
  run : ∀ (r : Finset Row) (c : Finset Col), (↥r → ↥c → ℝ) → Call
  spec : ∀ (r : Finset Row) (c : Finset Col) (A : Row → Col → ℝ),
    r.Nonempty → c.Nonempty → (∀ j ∈ c, ∑ i ∈ r, (A i j)^2 ≤ 1) →
    let out := run r c (fun i j => A i.val j.val)
    (∀ i ∈ r, |∑ j ∈ c, if out.sign j then A i j else -A i j| < 99) ∧
    (out.ops : ℝ) ≤ Cost.fee ω M r.card c.card ∧
    (∀ w, (∀ i ∈ r, ∀ j ∈ c, Small w (A i j)) →
      out.bits ≤ C * (1 + r.card + c.card + r.card*c.card*(2*w+1))^d)

variable {I : Type} [Fintype I] (li : Li) (a : Layout I Row Col)
def entry (r : Row) (b : Col) := matrix a r b / 2

def call : Call :=
  if (rows a).Nonempty then
    li.run (rows a) (cols a) (fun r b => entry a r.val b.val)
  else ⟨fun _ => false, 0, 0⟩

theorem norm (h : Legal a) (b : Col) :
    ∑ r ∈ rows a, (entry a r b)^2 ≤ 1 := by
  simp only [entry, mul_pow, div_eq_mul_inv,← sum_mul]
  linarith [column_energy h b]

theorem li_spec (h : Legal a) :
    Balanced a (call li a).sign ∧
    ((call li a).ops:ℝ) ≤ Cost.fee li.ω li.M (rows a).card (cols a).card ∧
    (∀ w, (∀ r ∈ rows a, ∀ b ∈ cols a, Small w (entry a r b)) →
       (call li a).bits ≤ li.C * (1 + (rows a).card + (cols a).card +
         (rows a).card*(cols a).card*(2*w+1))^li.d) := by
  by_cases hr : (rows a).Nonempty
  · obtain ⟨r,hr'⟩ := id hr
    have hr : (rows a).Nonempty := ⟨r,hr'⟩
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp hr'
    have hc : (cols a).Nonempty := ⟨_, mem_image_of_mem a.col hi⟩
    obtain ⟨bal,ops,bits⟩ := li.spec (rows a) (cols a) (entry a) hr hc (fun j _ => norm a h j)
    rw [call,if_pos hr]
    refine ⟨transfer _ ?_,ops,bits⟩
    intro u hu
    have t := bal u hu
    simp only [entry,div_eq_mul_inv,← neg_mul,← ite_mul,← sum_mul, abs_mul,abs_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)] at t
    simp only [entry,div_eq_mul_inv]
    linarith
  · rw [call,if_neg hr]
    refine ⟨transfer _ (fun r h' => (hr ⟨r,h'⟩).elim),?_,fun _ _ => Nat.zero_le _⟩
    simp only [Nat.cast_zero,Cost.fee]
    have hM := li.pos
    have lg : 0 ≤ Real.log (2 * max (1:ℝ) (cols a).card) :=
      Real.log_nonneg (by linarith [le_max_left (1:ℝ) ((cols a).card:ℝ)])
    positivity

end
end FinalT1
