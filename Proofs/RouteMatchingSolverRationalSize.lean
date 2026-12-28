import RouteMatchingSolverRationalGuard
import RouteMatchingSolverRationalDiv

namespace SharpFlow.Tests.Ports.Numbered.Quote.Rational
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
open Finset

/-- Dense array encoding: a unary count for the list of rows and
for each row. Each nonnegative integer uses its binary digits and
a unary length prefix. Zero has one digit. Ragged arrays still have
a well-defined length; no maximum-entry value is encoded in unary. -/
def rowBits (r : Array ℕ) :=
  r.size + 1 + ∑ j : Fin r.size, (2 * width r[j] + 1)

def inputBits (a : Dense) :=
  a.size + 1 + ∑ i : Fin a.size, rowBits a[i]

variable {a : Dense} {m n W : ℕ}

theorem row_bound (s : Shape m n a)
    (bound : ∀ i j, i < m → j < n → read a i j ≤ W)
    (i : Fin a.size) :
    rowBits a[i] ≤ n+1 + n*(2*W+3) := by
  have h : a[i].size = n := s.row i.val i.isLt
  have ht : (∑ j : Fin a[i].size, (2 * width a[i][j] + 1)) ≤ n*(2*W+3) := by
    have t := Finset.sum_le_card_nsmul univ
      (fun j : Fin a[i].size => 2 * width a[i][j] + 1) (2*W+3) (by
        intro j _
        have p := bound i.val j.val (i.isLt.trans_eq s.1) (j.isLt.trans_eq h)
        rw [read_cell a _ _ i.isLt j.isLt] at p
        have le := (Nat.log2_le_self _).trans p
        change 2 * width (a[i.val]'i.isLt)[j.val] + 1 ≤ 2*W+3
        unfold width
        omega)
    simpa only [card_univ,Fintype.card_fin,smul_eq_mul,h] using t
  unfold rowBits
  omega

theorem input_bound (s : Shape m n a)
    (bound : ∀ i j, i < m → j < n → read a i j ≤ W) :
    inputBits a ≤ m+1 + m*(n+1 + n*(2*W+3)) := by
  have t := Finset.sum_le_card_nsmul univ
    (fun i : Fin a.size => rowBits a[i]) (n+1 + n*(2*W+3)) (fun i _ => row_bound s bound i)
  simp only [card_univ,Fintype.card_fin,smul_eq_mul] at t
  exact (Nat.add_le_add_left t _).trans_eq (by rw [s.1])

theorem absorb (K c : ℕ) (large : 2 ≤ K) : c ≤ K^c :=
  (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left large c)

theorem input_power (s : Shape m n a)
    (bound : ∀ i j, i < m → j < n → read a i j ≤ W) :
    inputBits a + 1 ≤ (m+n+W+2)^6 := by
  let K := m+n+W+2
  have hk : 2 ≤ K := by unfold K; omega
  have hn : n+1 ≤ K := by unfold K;omega
  have hm : m+1 ≤ K := by unfold K;omega
  have hw : 2*W+3 ≤ 2*K := by unfold K;omega
  have cell : n*(2*W+3) ≤ 2*K^2 :=
    (Nat.mul_le_mul (by omega : n ≤ K) hw).trans_eq (by ring)
  have z : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have nr : n+1 + n*(2*W+3) ≤ 3*K^2 := by omega
  have table : m*(n+1 + n*(2*W+3)) ≤ 3*K^3 :=
    (Nat.mul_le_mul (by omega : m ≤ K) nr).trans_eq (by ring)
  have y : K ≤ K^3 := Nat.le_self_pow (by decide) _
  have w := input_bound s bound
  have hc : 5 ≤ K^3 := by
    exact (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hk _)
  apply le_trans (b:=5*K^3) (by omega)
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by rw [←pow_add])

theorem guard_power (s : Shape m n a) (W : ℕ) :
    (guard a).2 ≤ (m+n+W+2)^7 := by
  let K := m+n+W+2
  have hk : 2 ≤ K := by unfold K;omega
  have hn : 16*n+8 ≤ 16*K := by unfold K;omega
  have hm : m ≤ K := by unfold K;omega
  have h : m*(16*n+8) ≤ 16*K^2 := (Nat.mul_le_mul hm hn).trans_eq (by ring)
  have sq : 1 ≤ K^2 := Nat.one_le_pow 2 _ (by omega)
  have t := guard_cost s
  apply le_trans (b:=32*K^2) (by omega)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 5)).trans_eq (by rw [←pow_add])

#print axioms input_power
#print axioms guard_power
end SharpFlow.Tests.Ports.Numbered.Quote.Rational
