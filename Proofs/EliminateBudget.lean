import EliminateAsymptotic

namespace SharpFlow.Advice
namespace Eliminate

/-- Polynomial bounds per prime and polylogarithmically many primes
for all possible query lengths up to a common bound. -/
structure SourceBounds (A : Advised) (c : Nat) : Prop where
  slots : ∀ r q, q ≤ 2^r → A.slots q ≤ (r+2)^c
  table : ∀ i, A.width i ≤ (i+2)^c
  certificate : ∀ i, A.cert i ≤ (i+2)^c
  validation : ∀ i, Program.cost (A.verifier i) ≤ (i+2)^c
  decision : ∀ q, Program.cost (A.decision q) ≤ (q+2)^c

def degree (c : Nat) := c + (c+2)*c

theorem nat_sum_append (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

theorem bit_sum {L k : Nat} (f : Nat → Nat) (h : ∀ i < L, f i ≤ k) :
    ((List.range L).map f).sum ≤ L*k := by
  induction L with
  | zero => simp
  | succ L ih =>
    have recsum := ih (fun i e => h i (by omega))
    rw [List.range_succ,List.map_append,nat_sum_append,Nat.succ_mul]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add recsum (h L (Nat.lt_succ_self L))

theorem add_two_bound (a c : Nat) : (a+2)^c + 2 ≤ (a+2)^(c+2) := by
  have K := Nat.pow_le_pow_left (show 2 ≤ a+2 by omega) 2
  have Y : 1 ≤ (a+2)^c := Nat.pow_pos (by omega)
  rw [Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ K)
  omega

theorem exponent_add_two (r : Nat) : 2^r + 2 ≤ 2^(r+2) := by
  have : 1 ≤ 2^r := Nat.one_le_two_pow
  rw [Nat.pow_add]
  omega

theorem SourceBounds.budget {A : Advised} {c : Nat} (H : SourceBounds A c) :
    Budget A (degree c) := by
  constructor
  · intro r q small
    have u := H.slots r q small
    have h (i) (hi : i < A.slots q) : A.width i ≤ (r+2)^((c+2)*c) := by
      apply Nat.le_trans (H.table i)
      rw [Nat.pow_mul]
      apply Nat.pow_le_pow_left
      exact Nat.le_trans (by omega) (add_two_bound r c)
    rw [degree,Nat.pow_add]
    exact Nat.le_trans (bit_sum _ h) (Nat.mul_le_mul_right _ u)
  · intro r q small
    have h := exponent_add_two r
    apply Nat.le_trans (H.decision q)
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (show q+2 ≤ 2^(r+2) by omega) c)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by unfold degree;omega))

theorem SourceBounds.row {A : Advised} {c : Nat} (H : SourceBounds A c) :
    ∃ r, RowBound A r := by
  have poly : Moderate (fun j => (((j+1)+2)*c+2)*c) :=
    ((((Moderate.var.add (Moderate.const 1)).add (Moderate.const 2)).mul
        (Moderate.const c)).add (Moderate.const 2)).mul (Moderate.const c)
  obtain ⟨r,hr⟩ := poly
  refine ⟨r, fun q j h => ?_⟩
  have u := H.slots _ q (Nat.le_of_lt h)
  have v := A.fits q q (Nat.le_refl _)
  have z := Nat.pow_le_pow_left (exponent_add_two (j+1)) c
  rw [← Nat.pow_mul] at z
  have y := exponent_add_two (((j+1)+2)*c)
  have l : A.row q + 2 ≤ 2^(((j+1)+2)*c+2) := by omega
  have p : (A.row q + 2)^c ≤ 2^((j+2)^r) := by
    have p := Nat.pow_le_pow_left l c
    rw [← Nat.pow_mul] at p
    exact Nat.le_trans p (Nat.pow_le_pow_right (by decide) (hr j))
  exact ⟨Nat.le_trans (H.table _) p, Nat.le_trans (H.certificate _) p,
    Nat.le_trans (H.validation _) p⟩

theorem SourceBounds.subpower {A : Advised} {c : Nat} (H : SourceBounds A c) (s : A.Spec)
    (k : Nat) : ∃ q₀, ∀ q, q₀ ≤ q → (A.totalCharge s (A.row q))^k ≤ q := by
  obtain ⟨_,h⟩ := H.row
  exact row_subpower s H.budget h k

end Eliminate
end SharpFlow.Advice

