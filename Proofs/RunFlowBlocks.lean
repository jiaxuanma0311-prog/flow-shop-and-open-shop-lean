import RunFlowScan

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


/-- Precompute d↦2^d by successive doublings and store the quota,
    integer threshold and rational multiplier for each class distance.
    The counter array includes index H. The same paid scan supplies the
    block number at every prefix, including the final column count. -/
def blocks (e : ℕ → ℕ) (H L : ℕ) : ℕ → (ℕ × (ℕ → ℕ)) × ℕ
  | 0 => ((0,fun _ => 0),H+1)
  | n+1 =>
    let x := blocks e H L n
    let k := e n
    if k < L ∧ quota (L-k) ≤ x.1.2 k + 1 then
      ((x.1.1+1,fun _ => 0),x.2+(H+7))
    else ((x.1.1,fun a => x.1.2 a + if k = a then 1 else 0),x.2+6)

theorem blocks_spec (e : ℕ → ℕ) (H L n : ℕ) :
    (blocks e H L n).1 = FlowShop.Multiscale.scan e L n ∧
    (blocks e H L n).2 ≤ H+1+n*(H+7) := by
  induction n with
  | zero => simp [blocks,FlowShop.Multiscale.scan]
  | succ n ih =>
    rw [blocks,FlowShop.Multiscale.scan,ih.1,Nat.succ_mul n]
    split <;> exact ⟨rfl,by dsimp;omega⟩

def blockCost (s : Shop) :=
  let p := build s
  16 * (p.H+1) + ∑ l : Round s, ∑ j,
    (blocks (p.e j) p.H (l.val+1) (p.n j)).2

theorem block_cost (s : Shop) (hn : 0 < s.n) : blockCost s ≤ 540*(s.n*s.m)^3 := by
  let N := s.n*s.m
  let H := (build s).H
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have ns : s.n ≤ N := Nat.le_mul_of_pos_right _ s.pos
  have pos : 0 < N := Nat.mul_pos hn s.pos
  have h1 : H^2 ≤ 20*N := (levels s).1.trans (Nat.mul_le_mul_left _ hm)
  have h2 : H ≤ 20*N := (levels s).2.trans (Nat.mul_le_mul_left _ hm)
  have a (l : Round s) :
      (∑ j, (blocks ((build s).e j) H (l.val+1) ((build s).n j)).2) ≤
      N*(H+1) + N*(H+7) := by
    have q : ∑ j, (build s).n j ≤ N := by
      simpa only [N,Op,Paths.Op,Fintype.card_sigma,Fintype.card_fin] using op_count s
    apply le_trans (sum_le_sum (fun j _ => (blocks_spec _ _ _ _).2))
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ns) (Nat.mul_le_mul_right _ q)
  apply le_trans (Nat.add_le_add_left (sum_le_sum (fun l _ => a l)) _)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  change 16*(H+1)+H*(N*(H+1)+N*(H+7)) ≤ 540*N^3
  have n := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
  have v := Nat.pow_le_pow_right pos (by decide : 1 ≤ 3)
  rw [pow_one] at v
  nlinarith [Nat.mul_le_mul_left N h1,Nat.mul_le_mul_left N h2]


/-- Stage H sums the block reservations; each lower stage then uses
    one conditional addition per compressed operation. The fixed charge
    covers the reserve index, product, sum, shift and level counter. -/
def clockCost (s : Shop) := Fintype.card (Op s) * (1 + 6*(build s).H)

theorem refresh {ω M : ℝ} (s : Shop) (o : Oracle ω M) (l : Round s) (u : Op s) :
    let j := l.val
    let z := (call o (j+1) (clock s o l)).1
    (build s).clk (finalSigns s o) j u =
      clock s o l u + if z ((build s).group (j+1) u) then 2^j else 0 := by
  intro j z
  have b := (build s).moves (finalSigns s o) j l.isLt u
  rw [calls_agree s o (j+1) (Nat.succ_pos _) l.isLt] at b
  exact b

theorem clock_cost (s : Shop) (hn : 0 < s.n) :
    clockCost s ≤ 121*(s.n*s.m)^2 := by
  have b := (levels s).2.trans (Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left s.m hn))
  have pos := Nat.mul_pos hn s.pos
  apply le_trans (Nat.mul_le_mul (op_count s)
    (show 1+6*(build s).H ≤ 121*(s.n*s.m) by omega))
  exact le_of_eq (by ring)


end
end FlowShop.RunFlow

