import RunFlowCharge

/-! One sort per level. Each machine and active class scans the
    ordered list once. The additional unit per operation tests class
    membership and the scan stores the pre-update group index. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {ω M : ℝ}

def keyWork (s : Shop) (o : Oracle ω M) (l : Round s) :=
  let t := clock s o l
  let order := sorted t
  (3 * Fintype.card (Op s) + order.2) +
  ∑ x : Fin s.m, ∑ k : Fin (l.val+1),
    let w := (build s).classW x k.val
    let T := threshold (l.val+1-k.val) * (build s).R
    (counted (Greedy.vector w (key t)) T (Fintype.card (Op s))).2 +
      Fintype.card (Op s)

theorem key_cost (s : Shop) (o : Oracle ω M) (hn : 0 < s.n) :
    ∑ l, keyWork s o l ≤ 160 * (s.n*s.m)^3 := by
  let N := s.n*s.m
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have pos : 0 < N := Nat.mul_pos hn s.pos
  have a : Fintype.card (Op s) ≤ N := op_count s
  have h1 := (levels s).1.trans (Nat.mul_le_mul_left _ hm)
  have h2 := (levels s).2.trans (Nat.mul_le_mul_left _ hm)
  have b (l : Round s) :
      keyWork s o l ≤ (3*N+N^2) + s.m*((build s).H*(4*N)) := by
    refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a) (exact_sort _).2) ?_
    have scan (w T) : (counted w T (Fintype.card (Op s))).2 + Fintype.card (Op s) ≤ 4*N := by
      have := (scan_cost w T (Fintype.card (Op s))).2
      omega
    apply le_trans (sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => scan _ _)))
    rw [sum_const,sum_const,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l.isLt)
  apply le_trans (sum_le_sum (fun l _ => b l))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have n : N ≤ N^2 := by rw [sq];exact Nat.le_mul_of_pos_left _ pos
  calc
    _ = (build s).H*(3*N+N^2) + (build s).H^2*s.m*(4*N) := by ring
    _ ≤ 20*N*(4*N^2) + 20*N*N*(4*N) :=
      Nat.add_le_add (Nat.mul_le_mul h2 (by omega))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hm))
    _ = _ := by unfold N;ring

def prefixCost (s : Shop) (o : Oracle ω M) (l : Round s) (x : Fin s.m)
    (k : Fin (l.val+1)) (u : Op s) :=
  let v := key (clock s o l)
  let w := (build s).classW x k.val
  let T := threshold (l.val+1-k.val) * (build s).R
  counted (Greedy.vector w v) T ((Greedy.enumeration v).symm u).val

theorem exact_labels (s : Shop) (o : Oracle ω M) (l : Round s) (x : Fin s.m)
    (k : Fin (l.val+1)) (u : Op s) (h : (build s).expn u = k.val) :
    (prefixCost s o l x k u).1.1 =
      ((build s).rows (l.val+1) (key (clock s o l)) x u).val := by
  simp only [Paths.rows,h]
  exact (label_cost _ _ _ _).1

end
end FlowShop.RunFlow

