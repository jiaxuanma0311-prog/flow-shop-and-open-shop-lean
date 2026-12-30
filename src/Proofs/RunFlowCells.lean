import RunFlowCharge

/-! Numerical matrix assembly after preprocessing. Nominal powers,
    block numbers, row labels, column weights and coefficients are
    cached. Each summand tests three labels, multiplies once on a
    match and adds once. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {ω M : ℝ}

def entryStep (s : Shop) (l : Round s) (t : Op s → ℕ)
    (r : (build s).Row (l.val+1)) (j : (build s).Col (l.val+1)) (i : ℕ) : ℚ × ℕ :=
  let p := build s
  let z := p.extend (p.rows (l.val+1) (key t)) 0
  let hit := block (p.e j.1) (l.val+1) i = j.2.val ∧ p.e j.1 i = r.1.val ∧
    z j.1 r.2.1 i = r.2.2
  if hit then (p.c j.1 r.2.1 i * FlowShop.Multiscale.wt (l.val+1-r.1.val),6) else (0,5)

def entryLoop (s : Shop) (l : Round s) (t : Op s → ℕ)
    (r : (build s).Row (l.val+1)) (j : (build s).Col (l.val+1)) : ℕ → ℚ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let a := entryLoop s l t r j i
    let b := entryStep s l t r j i
    (a.1+b.1,a.2+b.2)

theorem entry_bound (s : Shop) (l : Round s) (t : Op s → ℕ)
    (r : (build s).Row (l.val+1)) (j : (build s).Col (l.val+1)) (n : ℕ) :
    (entryLoop s l t r j n).1 =
      entry ((build s).e j.1) n (l.val+1) j.2.val r.1.val ((build s).c j.1)
        ((build s).extend ((build s).rows (l.val+1) (key t)) 0 j.1) r.2.1 r.2.2 ∧
    (entryLoop s l t r j n).2 ≤ 6*n := by
  induction n with
  | zero => simp [entry,entryLoop]
  | succ i ih =>
    have e :
        (entryStep s l t r j i).1 =
          term ((build s).e j.1) (l.val+1) j.2.val r.1.val ((build s).c j.1)
            ((build s).extend ((build s).rows (l.val+1) (key t)) 0 j.1) r.2.1 r.2.2 i ∧
        (entryStep s l t r j i).2 ≤ 6 := by
      simp only [entryStep,term]
      split <;> simp
    rw [entryLoop]
    constructor
    · dsimp only
      rw [ih.1,e.1,entry,entry,sum_range_succ]
    · dsimp only
      omega

def cell (s : Shop) (l : Round s) (t : Op s → ℕ)
    (r : ↥(live (l.val+1) t)) (j : (build s).Col (l.val+1)) :=
  entryLoop s l t r.val j ((build s).n j.1)

theorem exact_cell (s : Shop) (l : Round s) (t : Op s → ℕ)
    (r : ↥(live (l.val+1) t)) (j : (build s).Col (l.val+1)) :
    (cell s l t r j).1 = mat (l.val+1) t r j ∧ (cell s l t r j).2 ≤ 6*s.m :=
  ⟨(entry_bound s l t r.val j _).1,
    (entry_bound s l t r.val j _).2.trans (Nat.mul_le_mul_left _ (pieces j.1))⟩

def matrixCost (s : Shop) (o : Oracle ω M) :=
  ∑ l : Round s, ∑ r : ↥(live (l.val+1) (clock s o l)),
    ∑ j, (cell s l (clock s o l) r j).2

theorem matrix_cost (s : Shop) (hn : 0 < s.n) (o : Oracle ω M) :
    matrixCost s o ≤ 120*(s.n*s.m)^4 := by
  let N := s.n*s.m
  have a (l : Round s) :
      ∑ r : ↥(live (l.val+1) (clock s o l)), ∑ j, (cell s l (clock s o l) r j).2 ≤
      N^2 * (cols s l * (6*N)) := by
    have u := sum_le_sum (s:=univ) (fun r _ => sum_le_sum (s:=univ) (fun j _ =>
      (exact_cell s l (clock s o l) r j).2.trans
        (Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left s.m hn))))
    simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at u
    exact u.trans (Nat.mul_le_mul_right _ (row_count s hn o l))
  apply le_trans (sum_le_sum (fun l _ => a l))
  rw [← mul_sum,← sum_mul]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (sum_cols s)))
    (le_of_eq (by unfold N;ring))


end
end FlowShop.RunFlow

