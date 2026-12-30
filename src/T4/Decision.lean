import T4.Ratio

/-! The oracle call is on the emitted dense matrix. Runtime on a promised
input is measured as a polynomial of the order, which is equivalent to a
polynomial of the fixed-alphabet dense input length. -/
namespace FinalT4

variable {n m : Nat} (f : Formula (Fin n) (Fin m))

def runSAT (judge : Dense → Bool × Nat) :=
  let r := compileSAT f
  let h := judge r.1
  (h.1,r.2+h.2+4)

def FastOnPromise {A : Type} (solve : Dense → A × Nat) (c d : Nat) :=
  ∀ {D : Type} [Catalog D] [Fintype D] (P : D → D → Nat), Balanced P →
    (RealBest P 6 ∨ RealBest P 8) → (solve (dense P)).2 ≤ c * (Fintype.card D + 1)^d

theorem decision (judge : Dense → Bool × Nat) (sep : Separates (fun a => (judge a).1)) :
    (runSAT f judge).1 = true ↔ SAT f := by
  simp only [runSAT,compile_eq]
  have h := sep (output f) (output_balanced f)
  by_cases hs : SAT f
  · exact iff_of_true (h.1 (yes_real f hs)) hs
  · exact iff_of_false (by simpa using h.2 (no_real f hs)) hs

theorem promise : RealBest (output f) 6 ∨ RealBest (output f) 8 := by
  by_cases h : SAT f
  · exact Or.inl (yes_real f h)
  · exact Or.inr (no_real f h)

theorem decision_cost (judge : Dense → Bool × Nat) {c d : Nat}
    (fast : FastOnPromise judge c d) :
    (runSAT f judge).2 ≤ (10^14 + c*1000^d + 4) * (m+n+1)^(4+d) := by
  have t := fast (output f) (output_balanced f) (promise f)
  have k := compile_cost f
  let u := m+n+1
  have hu : 0 < u := Nat.succ_pos _
  have e : Fintype.card (Index f) + 1 ≤ 1000*u := by rw [dimension]; unfold u; omega
  have y := t.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left e d))
  rw [Nat.mul_pow,← Nat.mul_assoc] at y
  have y' := y.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (show d ≤ 4+d by omega)))
  have k' := k.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (show 4 ≤ 4+d by omega)))
  simp only [runSAT,compile_eq]
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add k' y') (Nat.le_mul_of_pos_right _ (Nat.pow_pos hu))

theorem judge_cost (solve : Dense → (Nat × Nat) × Nat) {c d : Nat}
    (fast : FastOnPromise solve c d) (bits : ∀ a, outputBits (solve a).1 ≤ (solve a).2) :
    FastOnPromise (runBelow solve) (32*(c+1)) d := by
  intro D _ _ P bal hp
  apply le_trans (runBelow_cost _ _ (bits _))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (fast P bal hp) (Nat.pow_pos (Nat.succ_pos _))

theorem approximation_to_sat {ρ : ℝ} {c d : Nat} (solve : Dense → (Nat × Nat) × Nat)
    (_lo : 1 ≤ ρ) (lt : ρ < 4/3) (qual : Approximates ρ (fun a => (solve a).1))
    (fast : FastOnPromise solve c d) (bits : ∀ a, outputBits (solve a).1 ≤ (solve a).2) :
    ((runSAT f (runBelow solve)).1 = true ↔ SAT f) ∧
    (runSAT f (runBelow solve)).2 ≤
      (10^14 + (32*(c+1))*1000^d + 4) * (m+n+1)^(4+d) := by
  refine ⟨decision f _ ?_,decision_cost f _ (judge_cost solve fast bits)⟩
  rw [show (fun a => (runBelow solve a).1) = _ from funext (runBelow_eq solve)]
  exact gap_of_ratio lt qual

end FinalT4
