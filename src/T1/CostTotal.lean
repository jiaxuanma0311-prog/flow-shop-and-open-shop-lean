import T1.Cost
import T1.CostInput
import T1.CostLedger

namespace FinalT1.Cost
open Finset

/-- Padded bit charge for the elementary trace. The whole tape may
be scanned for an indexed lookup. Each visit allocates at most one
word per write. Fixed-width schoolbook operations fit in the cubic
allowance. The signing subroutine has its own bit charge. -/
def localBits (L a : ℕ) := a * (2 + (L+a) * (256*L))^3
def bitTime (s : Shop) (rows cols bits : Fin s.q → ℕ) :=
  localBits (input s) (extra s rows cols) + ∑ j, bits j

def polynomial (C d L : ℕ) :=
  localBits L (4096*L^5) + L * (C * (64*L^4)^d)

theorem sparse_extra {s : Shop} {rows cols : Fin s.q → ℕ}
    (hr : ∀ i, rows i ≤ s.N*s.q) (hc : ∀ i, cols i ≤ s.N) :
    extra s rows cols ≤ 4096*(input s)^5 := by
  have l := input_N s
  have h := input_q s
  have hp := input_pos s
  refine (extra_bound hr hc).trans ?_
  have e : (s.N+1)^2*s.q^3 ≤ (input s)^5 := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left l 2) (Nat.pow_le_pow_left h 3)).trans_eq ?_
    ring
  have f : (s.N+1)^3 ≤ (input s)^5 :=
    (Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right hp (by decide))
  omega

theorem matrixBits {s : Shop} {r c : ℕ}
    (hr : r ≤ s.N*s.q) (hc : c ≤ s.N) :
    1 + r + c + r*c*(2*(8*s.q+2*Nat.log 2 s.B+8)+1) ≤ 64*(input s)^4 := by
  let L := input s
  have a : 1 ≤ L := input_pos s
  have b : s.N ≤ L := Nat.le_of_succ_le (input_N s)
  have e : s.q ≤ L := input_q s
  have f : Nat.log 2 s.B ≤ L := input_logB s
  have v : c ≤ L := hc.trans b
  have u : r ≤ L^2 := hr.trans (by rw [sq]; exact Nat.mul_le_mul b e)
  have w : 2*(8*s.q+2*Nat.log 2 s.B+8)+1 ≤ 37*L := by omega
  have g : r*c*(2*(8*s.q+2*Nat.log 2 s.B+8)+1) ≤ 37*L^4 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul u v) w).trans_eq ?_
    ring
  have h₁ : L ≤ L^4 := by simpa using Nat.pow_le_pow_right a (by decide : 1 ≤ 4)
  have h₂ : L^2 ≤ L^4 := Nat.pow_le_pow_right a (by decide)
  change _ ≤ 64*L^4
  omega

theorem bitTotal {s : Shop} {C d : ℕ}
    {rows cols bits : Fin s.q → ℕ} (hr : ∀ j, rows j ≤ s.N*s.q)
    (hc : ∀ j, cols j ≤ s.N)
    (hb : ∀ j, bits j ≤ C * (1 + rows j + cols j +
      rows j * cols j * (2*(8*s.q + 2*Nat.log 2 s.B + 8)+1)) ^ d) :
    bitTime s rows cols bits ≤ polynomial C d (input s) := by
  apply Nat.add_le_add
  · have h := sparse_extra hr hc
    unfold localBits
    gcongr
  · have h := sum_le_sum (s:=univ) (fun j _ => (hb j).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (matrixBits (hr j) (hc j)) d)))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (input_q s))

theorem resources {s : Shop} {ω M : ℝ} {C d : ℕ}
    (lo : 2 < ω) (hi : ω < 593/250) (hM : 0 ≤ M)
    (rows cols calls bits : Fin s.q → ℕ)
    (hr : ∀ j, rows j ≤ s.N*s.q) (hc : ∀ j, cols j ≤ s.N)
    (hs : ∀ j, (calls j:ℝ) ≤ fee ω M (rows j) (cols j))
    (hb : ∀ j, bits j ≤ C * (1 + rows j + cols j +
      rows j * cols j * (2*(8*s.q + 2*Nat.log 2 s.B + 8)+1)) ^ d) :
    ((extra s rows cols + ∑ j, calls j : ℕ):ℝ) ≤
      constant ω M 278528 * ((s.n*s.m:ℕ):ℝ)^exponent ∧
    bitTime s rows cols bits ≤ polynomial C d (input s) := by
  have hp := Nat.mul_pos s.hn (show 0 < s.m by have := s.hm; omega)
  exact ⟨total_operations lo hi hM hp (pow_q s) (cube_q s) rows cols calls
    (fun j => (hr j).trans (Nat.mul_le_mul_right _ s.N_le))
    (fun j => (hc j).trans s.N_le) hs (extra_cubic hr hc), bitTotal hr hc hb⟩

end FinalT1.Cost
