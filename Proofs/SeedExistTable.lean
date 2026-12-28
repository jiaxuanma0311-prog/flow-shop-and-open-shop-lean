import SeedExistCount

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A R Q : Type} {P b W width : ℕ} {δ : ℝ}

def complement (p : Program A Q) : Program A Q where
  step := p.step
  accept x := !p.accept x

theorem row_complement (p : Program A Q) (row : ℕ → A) (n : ℕ) (x : Q) :
    onRow (complement p) row n x + onRow p row n x = 1 := by
  induction n generalizing x with
  | zero => cases h : p.accept x <;> simp [onRow,complement,h]
  | succ n ih => rw [onRow,onRow]; exact ih _

variable [Fintype A] [Nonempty A] [Fintype R] [Nonempty R]

theorem independent_complement (p : Program A Q) (n : ℕ) (x : Q) :
    fresh (complement p) n x + fresh p n x = 1 := by
  rw [←uniform_row,←uniform_row,←mean_add]
  simp_rw [row_complement,mean_const]

/-- Complementation is internal to the same program class. A single good
    table therefore gives both tails simultaneously. -/
theorem both {table : R → ℕ → A} (g : good table W width δ)
    [Fintype Q] (size : Fintype.card Q ≤ width) (p : Program A Q) (x : Q) :
    |mean (fun i => onRow p (table i) W x) - fresh p W x| ≤ δ := by
  have one : mean (fun i => onRow (complement p) (table i) W x) +
      mean (fun i => onRow p (table i) W x) = 1 := by
    rw [←mean_add]
    simp_rw [row_complement,mean_const]
  rw [abs_sub_le_iff]
  constructor
  · linarith [g Q size p x]
  · linarith [g Q size (complement p) x, independent_complement p W x]

/-- Bit length of P^(b+1000)-1, as in the advice-verification algorithm. -/
def rowBits (P b : ℕ) := (P^(b+1000)-1).log2 + 1
abbrev Rows (P b : ℕ) := Fin (rowBits P b) → Bool

theorem rows_card (p : 2 ≤ P) (b : ℕ) :
    P^(b+1000) ≤ Fintype.card (Rows P b) ∧
    Fintype.card (Rows P b) < 2*P^(b+1000) := by
  have bound : 2 ≤ P^(b+1000) := p.trans (Nat.le_self_pow (by omega) _)
  simp only [Rows,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,rowBits]
  have lo := Nat.lt_log2_self (n:=P^(b+1000)-1)
  have hi := Nat.log2_self_le (n:=P^(b+1000)-1) (by omega)
  constructor
  · omega
  · rw [pow_succ]
    omega

theorem paper_table (p : 2 ≤ P) (aw : Fintype.card A ≤ P^b) (ww : W < 2*P) :
    ∃ rows : Rows P b → Fin W → A,
      good (fun i => extend (rows i)) W (P^500) (1/(P:ℝ)^110) ∧
      ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ P^500 → ∀ (q : Program A Q) x,
        |mean (fun i => onRow q (extend (rows i)) W x) - fresh q W x| ≤ 1/(P:ℝ)^110 := by
  obtain ⟨table,g⟩ := exists_good (by positivity) (capacity p aw ww (rows_card p b).1)
  let rows (i : Rows P b) (j : Fin W) := table i j.val
  have g' : good (fun i => extend (rows i)) W (P^500) (1/(P:ℝ)^110) := by
    intro Q _ size q x
    have agree (i : Rows P b) : onRow q (extend (rows i)) W x = onRow q (table i) W x := by
      apply row_ext
      intro j hj
      rw [extend,dif_pos hj]
    simp_rw [agree]
    exact g Q size q x
  exact ⟨rows,g',fun _ _ size q x => both g' size q x⟩

/-- The same table handles every scan and every start with a sufficiently
    small control after compression. -/
theorem table_for_scans (p : 2 ≤ P) (aw : Fintype.card A ≤ P^b) (ww : W < 2*P) :
    ∃ rows : Rows P b → Fin W → A, ∀ (C T : Type)
      [Fintype C] [LinearOrder T] [Fintype T] [Inhabited T]
      (s : Scan A C T) (K : ℕ), 0 < K → Fintype.card C * (K+1) ≤ P^500 →
        ∀ (c : C) (x : T),
          mean (fun i => onRow (exactProgram s) (extend (rows i)) W (c,x)) ≤
            fresh (exactProgram s) W (c,x) + (W:ℝ)*(1/(K:ℝ)) + 1/(P:ℝ)^110 := by
  obtain ⟨rows,g,_⟩ := paper_table p aw ww
  exact ⟨rows,fun _ _ _ _ _ _ s _ kp size c x => advice_bound s _ kp size g c x⟩

#print axioms paper_table
#print axioms table_for_scans

end Existence
end
end FlowShop.CurrentPaths.Seed
