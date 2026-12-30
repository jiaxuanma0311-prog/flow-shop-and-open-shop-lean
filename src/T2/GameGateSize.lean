import T2.GameGate

namespace FinalT2.GamePaper.Table
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 570000
set_option synthInstance.maxSize 8000

variable {n q d T u a : ℕ} [Fact q.Prime]
variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]

theorem dimensions (ht : 16 ≤ T) (hn : n ≤ T) (hd : d+2 ≤ T) (hq : q ≤ T^3) :
    Fintype.card (Node n q d) ≤ T^6 ∧ Fintype.card (Op n q d) ≤ T^6 := by
  have pos : 0 < T := by omega
  have l : T ≤ T^3 := Nat.le_self_pow (by decide) _
  have v : T^3 ≤ T^5 := Nat.pow_le_pow_right pos (by decide)
  have h : q + (d+1) ≤ T^4 := by
    rw [pow_succ T 3]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ ht)
  have k := Nat.mul_le_mul h hd
  rw [←pow_succ] at k
  have k' := (Nat.mul_le_mul_left (q+(d+1)) (show d+1 ≤ d+2 by omega)).trans k
  have a1 : (n+1)*(d+1) ≤ T^3 := by
    rw [show 3 = 2+1 from rfl,pow_succ]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul_left T ht; rw [sq];omega) (by omega)
  have a2 : n*(d+2) ≤ T^2 := by rw [sq]; exact Nat.mul_le_mul hn hd
  have a3 := Nat.mul_le_mul (show 2 ≤ T by omega)
    ((Nat.mul_le_mul_left n (show d+1 ≤ d+2 by omega)).trans a2)
  rw [←pow_succ'] at a3
  have le := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
  have enough := Nat.mul_le_mul_left (T^5) ht
  rw [←pow_succ] at enough
  norm_num at k k' a3 enough
  simp only [Node,Op,Kind,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ZMod.card]
  omega

theorem tape (ht : 16 ≤ T) (ha : 225 ≤ a) (hn : n ≤ T) (hd : d+2 ≤ T) (hq : q ≤ T^3)
    (hi : Fintype.card I ≤ T^a) (hj : Fintype.card J ≤ T^(a-12)) :
    Fintype.card (Tape I J n q d) ≤ T^(a+1) := by
  have step (b : ℕ) (h : b ≤ T^12) : Fintype.card J * b ≤ T^a := by
    have p := Nat.mul_le_mul hj h
    rw [←pow_add,show a-12+12=a by omega] at p
    exact p
  obtain ⟨vn,rn⟩ := dimensions ht hn hd hq
  have bound := Nat.mul_le_mul (Nat.mul_le_mul rn hq) hq
  rw [←pow_add,←pow_add] at bound
  have first := step _ ((Nat.mul_le_mul vn hq).trans
    ((pow_add T 6 3).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 6+3 ≤ 12))))
  have second := step _ bound
  have ge : 1 ≤ T^a := Nat.pow_pos (by omega)
  have cost := Nat.mul_le_mul_left (T^a) ht
  rw [←pow_succ] at cost
  unfold Tape Cell
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,ZMod.card]
  simp only [mul_assoc] at first second ⊢
  omega

theorem shrink (ht : 16 ≤ T) (ha : 225 ≤ a)
    (h : n^64 ≤ (T^2)^(30*a)) : n ≤ T^(a-12) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 64 ≠ 0)).mp
  rw [←pow_mul]
  rw [←pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem bank (hu : 16 ≤ u) (ha : 225 ≤ a)
    (hi : Fintype.card I ≤ (u^8)^(a+1)) (hc : Fintype.card C ≤ (u^8)^18) :
    Fintype.card (Rows.Tape u I C) ≤ (u^2)^(9*a) := by
  have ht : 16 ≤ u^8 := hu.trans (Nat.le_self_pow (by decide) _)
  have pos : 0 < u^8 := by omega
  have lim := hc.trans (Nat.pow_le_pow_right pos (show 18 ≤ a+25 by omega))
  have sub := Nat.mul_le_mul_left ((u^8)^24) hi
  rw [←pow_add,show 24+(a+1)=a+25 by omega] at sub
  have b := Nat.mul_le_mul_left ((u^8)^(a+25)) ht
  rw [←pow_succ] at b
  have l : 1 ≤ (u^8)^(a+25) := Nat.pow_pos pos
  unfold Rows.Tape Net.Bank.Tape
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (le_trans (by omega) b) ?_
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms tape
#print axioms bank
end FinalT2.GamePaper.Table
