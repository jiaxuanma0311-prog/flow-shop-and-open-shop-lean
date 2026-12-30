import EndFlowReal
import EndFlowScan
import SegmentCounts

/-! Sort one list of all compressed operations in each round.
    Even a separate pass over the full list for every machine and
    active exponent has cubic total scan cost. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


open FlowShop.Windows
variable {s : Shop}

theorem nSquared (n : ℕ) : n^2 ≤ 2*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases lt_or_ge n 3 with h|h
    · have e : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases e with rfl|rfl|rfl <;> decide
    rw [pow_succ 2 n]
    nlinarith

theorem levels (s : Shop) : (build s).H^2 ≤ 20*s.m ∧ (build s).H ≤ 20*s.m := by
  have a : 2^(build s).H < 10*K s := (D_limits s).2
  have b := nSquared (build s).H
  have c := (bounds s).2.1
  constructor
  · omega
  · have l : (build s).H < 2^(build s).H := Nat.lt_two_pow_self
    omega

theorem op_count (s : Shop) : Fintype.card (Op s) ≤ s.n*s.m := by
  simp only [Op,Paths.Op,Fintype.card_sigma,Fintype.card_fin]
  have b (j : Fin s.n) : (build s).n j ≤ s.m :=
    card_image_le.trans ((card_le_card (filter_subset _ _)).trans (card_range s.m).le)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_sum (s:=univ) (fun j _ => b j))

def orderOps (s : Shop) (f : Signs s) (l : Round s) :=
  keySort ((build s).clk f (l.val+1)) (univ : Finset (Op s)).toList

def thresholds (s : Shop) (f : Signs s) (l : Round s)
    (x : Fin s.m) (k : Fin (l.val+1)) :=
  let w := (build s).classW x k.val
  let t := (build s).clk f (l.val+1)
  let T := threshold (l.val+1-k.val) * (build s).R
  counted (Greedy.vector w t) T (Fintype.card (Op s))

def setup (s : Shop) (f : Signs s) :=
  ∑ l : Round s, ((orderOps s f l).2 +
    ∑ x : Fin s.m, ∑ k : Fin (l.val+1), (thresholds s f l x k).2)

theorem one_level (f : Signs s) (l : Round s) :
    (orderOps s f l).2 + (∑ x : Fin s.m, ∑ k : Fin (l.val+1), (thresholds s f l x k).2)
      ≤ (s.n*s.m)^2 + s.m * ((build s).H*(3*(s.n*s.m))) := by
  apply Nat.add_le_add
  · obtain ⟨_,_,b⟩ := sorted_cost ((build s).clk f (l.val+1)) (univ : Finset (Op s)).toList
    rw [length_toList,card_univ] at b
    exact b.trans (Nat.pow_le_pow_left (op_count s) _)
  · have a (x : Fin s.m) (k : Fin (l.val+1)) :
        (thresholds s f l x k).2 ≤ 3*(s.n*s.m) :=
      (scan_cost _ _ _).2.trans (Nat.mul_le_mul_left _ (op_count s))
    have b (x : Fin s.m) :
        ∑ k : Fin (l.val+1), (thresholds s f l x k).2 ≤ (build s).H*(3*(s.n*s.m)) := by
      apply le_trans (sum_le_sum (fun k _ => a x k))
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ l.isLt
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun x _ => b x))

theorem setup_bound (s : Shop) (hn : 0 < s.n) (f : Signs s) :
    setup s f ≤ 80 * (s.n*s.m)^3 := by
  have lo : s.m ≤ s.n*s.m := Nat.le_mul_of_pos_left _ hn
  have hi := (levels s).1.trans (Nat.mul_le_mul_left _ lo)
  have hh := (levels s).2.trans (Nat.mul_le_mul_left _ lo)
  apply le_trans (sum_le_sum (fun l _ => one_level f l))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  calc
    _ = (build s).H * (s.n*s.m)^2 + (build s).H^2 * s.m * (3*(s.n*s.m)) := by ring
    _ ≤ (20*(s.n*s.m))*(s.n*s.m)^2 + (20*(s.n*s.m))*(s.n*s.m)*(3*(s.n*s.m)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hh) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi lo))
    _ = _ := by ring

end
end FlowShop.Whole

