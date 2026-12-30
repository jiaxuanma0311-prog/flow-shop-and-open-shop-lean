import SeedExistTable

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A R Q : Type} {P W width : ℕ}

def runBit (p : Program A Q) (row : ℕ → A) : ℕ → Q → ℕ
  | 0, x => if p.accept x then 1 else 0
  | n+1, x => runBit p row n (p.step n x (row n))

theorem bit_correct (p : Program A Q) (row : ℕ → A) (n : ℕ) (x : Q) :
    (runBit p row n x : ℝ) = onRow p row n x ∧ runBit p row n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [runBit,onRow]; split <;> norm_num
  | succ n ih => rw [runBit,onRow]; exact ih _

variable [Fintype A] [Nonempty A]

/-- Number of suffixes accepted from a state, computed by backward sums. -/
def ways (p : Program A Q) : ℕ → Q → ℕ
  | 0, x => if p.accept x then 1 else 0
  | n+1, x => ∑ a, ways p n (p.step n x a)

omit [Nonempty A] in
theorem ways_correct (p : Program A Q) (n : ℕ) (x : Q) :
    fresh p n x = ways p n x / (Fintype.card A:ℝ)^n ∧
      ways p n x ≤ (Fintype.card A)^n := by
  induction n generalizing x with
  | zero => rw [ways,fresh]; split <;> norm_num
  | succ n ih =>
    rw [fresh,ways,pow_succ,pow_succ]
    constructor
    · simp_rw [fun y => (ih y).1]
      simp only [mean, Nat.cast_sum, div_eq_mul_inv, ←sum_mul, mul_inv_rev]
      ring
    · have est := sum_le_sum (s:=univ) (fun a _ => (ih (p.step n x a)).2)
      simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using est

variable [Fintype R] [Nonempty R] (table : R → ℕ → A)

def hits (p : Program A Q) (n : ℕ) (x : Q) := ∑ i, runBit p (table i) n x

omit [Nonempty R] [Fintype A] [Nonempty A] in
theorem hits_correct (p : Program A Q) (n : ℕ) (x : Q) :
    mean (fun i => onRow p (table i) n x) = hits table p n x / (Fintype.card R:ℝ) ∧
    hits table p n x ≤ Fintype.card R := by
  constructor
  · simp only [mean,hits,Nat.cast_sum,(bit_correct _ _ _ _).1]
  · simpa [hits] using sum_le_sum (s:=univ) (fun i _ => (bit_correct p (table i) n x).2)

/-- All quantities in the rejection test are natural numbers. -/
def rejects (P : ℕ) (d : Description A W width) :=
  (ways (machine d) W d.1 * P^110 + Fintype.card A^W) * Fintype.card R <
    hits table (machine d) W d.1 * (Fintype.card A^W * P^110)

theorem rejects_iff (hp : 0 < P) (d : Description A W width) :
    rejects table P d ↔ fresh (machine d) W d.1 + 1/(P:ℝ)^110 <
      mean (fun i => onRow (machine d) (table i) W d.1) := by
  rw [(ways_correct _ _ _).1,(hits_correct _ _ _ _).1]
  have ca : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have cr : 0 < (Fintype.card R:ℝ) := by exact_mod_cast Fintype.card_pos
  have p : 0 < (P:ℝ) := by exact_mod_cast hp
  field_simp
  rw [div_lt_div_iff₀ (by positivity) cr]
  unfold rejects
  exact_mod_cast (by rfl)

theorem certificate (hp : 0 < P) :
    ¬ good table W width (1/(P:ℝ)^110) ↔ ∃ d : Description A W width, rejects table P d := by
  constructor
  · intro bad
    by_contra no
    apply bad
    intro Q _ h p x
    obtain ⟨d,eq⟩ := represent h p x W
    have h' : ¬ rejects table P d := fun g => no ⟨d,g⟩
    rw [rejects_iff table hp,not_lt] at h'
    have fr : fresh (machine d) W d.1 = fresh p W x := by
      rw [←uniform_row,←uniform_row]
      simp_rw [eq]
    simp_rw [eq,fr] at h'
    exact h'
  · rintro ⟨d,r⟩ g
    exact not_le.mpr ((rejects_iff table hp d).mp r)
      (g (Fin width) (by rw [Fintype.card_fin]) (machine d) d.1)

#print axioms certificate

end Existence
end
end FlowShop.CurrentPaths.Seed
