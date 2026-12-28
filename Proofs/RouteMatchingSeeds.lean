import RouteMatchingBudget
namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 280000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000

open SharpFlow.Advice.Eliminate FlowShop.CurrentPaths
open Joint.Forest Joint.Family Seed Seed.Existence

abbrev layers (b P : ℕ) := levels (D b P) P
abbrev Axis (b P i : ℕ) := (chain (D b P) (Seed.Existence.Rows P (b+793)) i).U
variable (H : Provider) {b P q : ℕ}

/- Replace the entire family of auxiliary graphs in with_table. -/
include H in
theorem layer_ports (rank : ∀ i < layers b P, Rank (Axis b P i)) (hp : 2 ≤ P) :
    ∀ i < levels (D b P) P,
      Joint.Forest.Ports (chain (D b P) (Seed.Existence.Rows P (b+793)) i).U (PortString P) P :=
  fun i hi => seed_ports H (rank i hi) hp

theorem layer_volume (hp : 4 ≤ P) :
    ∑ i ∈ range (layers b P), Fintype.card (Axis b P i) ≤
      Fintype.card (Traversal.Ω b P) := by
  let d := D b P
  let l := layers b P
  have large : 2 ≤ d := (show 2 ≤ P by omega).trans
    (Nat.le_mul_of_pos_left _ (by unfold depthFactor; omega))
  have count : l ≤ 2^d :=
    (boundaries hp d large).2.2.2.2.trans Nat.lt_two_pow_self.le
  have mono (i : ℕ) (hi : i ∈ range l) :
      Fintype.card (Axis b P i) ≤ Fintype.card (Axis b P l) := by
    unfold Axis
    rw [chain_size,chain_size]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (mem_range.mp hi).le)
  apply (sum_le_sum (s:=range l) (fun i hi => mono i hi)).trans
  rw [sum_const,card_range,smul_eq_mul,Fintype.card_prod]
  apply le_trans _ (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  change l*Fintype.card (Axis b P l) ≤ Fintype.card ((Fin d → Bool) × Axis b P l)
  rw [Fintype.card_prod]
  have two : Fintype.card ((Fin d → Bool)) = 2^d := by simp [Bits]
  rw [two]
  exact Nat.mul_le_mul_right _ count

def rowExp (b : ℕ) := seedFactor (depthFactor (2^b)) (b+793)
theorem seed_size (b : ℕ) (hp : 2 ≤ P) :
    Fintype.card (Traversal.Ω b P) ≤ 2^(rowExp b*P) := by
  rw [Traversal.seed_bits]
  exact Nat.pow_le_pow_right (by decide) (branch_linear _ _ _ hp)

noncomputable def seedFees (b P : ℕ) :=
  ∑ i ∈ range (layers b P), price H (2^13) (Fintype.card (Axis b P i))

theorem seed_fee (b : ℕ) (hp : 4 ≤ P) (prime : P = Prime.row q + 2) :
    seedFees H b P ≤ (q+2)^power H (4*rowExp b+13) :=
  (family H _ _ fixedOk.1 fixedOk.2 (layer_volume (b:=b) hp)).trans
    (fixed_price H prime (seed_size b (by omega)))

theorem follow_cost (hp : 2 ≤ P) (prime : P = Prime.row q+2) :
    8 * turns P ≤ (q+2)^(3+4*61) := by
  have b : P ≤ (q+2)^4 := (Nat.lt_two_pow_self.le.trans
    (by rw [prime];exact Prime.radix_bound q))
  have t : turns P ≤ P^61 := Nat.lt_two_pow_self.le.trans (turn_range hp).2
  rw [pow_add (q+2) 3,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 3)
    (t.trans (Nat.pow_le_pow_left b _))

end SharpFlow.Tests.Ports.Numbered

