import RoutePivot

namespace SharpFlow.Elimination

/-- Query counts for the gate relation on a tape of length N. There are
    three unary relations, one ternary, two binary, plus N linear rows. -/
def slots (N : ℕ) := N^3 + 2*N^2 + 4*N

/-- Scalar charge for constructing one letter with dense, indexed rows.
    The cost model treats a gate test, a port transition and an indexed
    read as primitive operations. The first term accounts for the gate
    scans; each coordinate of a retained equation is allotted a dense
    readout sum and constant work. The middle terms are the exact dense
    elimination bounds from RoutePivot. The last term covers two walks,
    a power by repeated multiplication and a pass over the output row.
    Creation of input tables and their numbering is not included. -/
def letter {A K : Type} [Field K] [DecidableEq K]
    (N J P i k : ℕ) (cs : List A) (rs : List (A → K)) :=
  slots N + rs.length*cs.length*(4*J+16) +
    (setup cs rs + (compile cs rs).length*(2*cs.length+1) + cs.length) +
    (i+k+P+4*cs.length+16)

theorem letter_bound {A K : Type} [Field K] [DecidableEq K]
    {N J P i k m : ℕ} {cs : List A} {rs : List (A → K)}
    (hi : i < P) (hk : k < P) (hm : P ≤ m)
    (rows : rs.length ≤ slots N) (hn : N ≤ m) (hj : J ≤ m) (hc : cs.length ≤ m) :
    letter N J P i k cs rs ≤ 512*m^7 := by
  have pos : 1 ≤ m := by omega
  have sm : m ≤ m^3 := Nat.le_self_pow (by decide) _
  have sq : m^2 ≤ m^3 := Nat.pow_le_pow_right pos (by decide)
  have sm7 : m ≤ m^7 := Nat.le_self_pow (by decide) _
  have hi7 : m^3 ≤ m^7 := Nat.pow_le_pow_right pos (by decide)
  have hi5 : m^5 ≤ m^7 := Nat.pow_le_pow_right pos (by decide)
  have n3 := Nat.pow_le_pow_left hn 3
  have n2 := Nat.pow_le_pow_left hn 2
  have sl : slots N ≤ 7*m^3 := by unfold slots; omega
  have r : rs.length + 1 ≤ 8*m^3 := by omega
  have prep : rs.length*cs.length*(4*J+16) ≤ 160*m^5 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul (by omega : rs.length ≤ 8*m^3) hc)
      (by omega : 4*J+16 ≤ 20*m)).trans_eq (by ring)
  have proc := (one_input cs rs).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left r 2) (by omega : 2*cs.length+1 ≤ 3*m))
  rw [show (8*m^3)^2*(3*m) = 192*m^7 by ring] at proc
  unfold letter
  omega

end SharpFlow.Elimination
