import T2.Score
namespace FinalT2.Bill
open FinalT2.Path Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option exponentiation.threshold 1000
variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A] [DecidableEq I]
    {d n : ℕ} (f : I → A → Bool)

omit [Fintype I] [Nonempty A] [DecidableEq I] in
theorem den_bound (d : ℕ) (i : I) : divisor f d i ≤ (2*d+1)*Fintype.card A := by
  unfold divisor
  calc
    _ ≤ ∑ _x : A, (2*d+1) := by
      refine sum_le_sum fun x _ => ?_
      unfold charge
      cases f i x <;> simp
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm]

theorem total_bound (d : ℕ) (r : Fin n → A) :
    total f d r ≤ Fintype.card I * ((2*d+1)*Fintype.card A)^(n*(1+Fintype.card I)) := by
  let K := (2*d+1)*Fintype.card A
  have kp : 1 ≤ K := by unfold K; exact Nat.mul_pos (by omega) Fintype.card_pos
  have g (i : I) : (∏ k, charge f d i (r k)*Fintype.card A) ≤ K^n := by
    calc
      _ ≤ ∏ _ : Fin n, K := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro k _
        apply Nat.mul_le_mul_right
        unfold charge
        cases f i (r k) <;> simp
      _ = _ := by simp
  have h (i : I) : (∏ j ∈ univ.erase i, (divisor f d j)^n) ≤ (K^n)^Fintype.card I := by
    calc
      _ ≤ ∏ _j ∈ univ.erase i, K^n := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun j _ => Nat.pow_le_pow_left (den_bound f d j) n)
      _ ≤ _ := by
        rw [prod_const]
        exact Nat.pow_le_pow_right (pow_pos kp _) (card_le_univ _)
  calc
    _ ≤ ∑ _i : I, K^n*(K^n)^Fintype.card I := sum_le_sum (fun i _ => Nat.mul_le_mul (g i) (h i))
    _ = _ := by
      rw [sum_const,card_univ,smul_eq_mul,pow_mul,pow_add,pow_one]

variable {P : ℕ}

theorem actual_table (hp : 2 ≤ P) :
    generate (test (Q:=letters P) (W:=segments P hp) (D:=states P hp))
      (P^300) (fun _ => 0) (rows (letters P) (segments P hp)) (countRows P) = constructed P hp :=
  generate_eq _ (pow_pos (by omega) 300) _ _ _

theorem bits_bound (hp : 2 ≤ P) (h : Large P) (hn : n ≤ countRows P)
    (r : Fin n → WordSet P hp) :
    total (test (D:=states P hp)) (P^300) r ≤ 2^(2^(1600*P)) := by
  let B := 2^P
  have pb : P ≤ B := Nat.lt_two_pow_self.le
  have bp : 2 ≤ B := hp.trans pb
  have I := programs_bound hp h
  have A := words_bound hp h
  have rows : n ≤ 2^(1560*P) := by
    refine hn.trans ((number_rows hp).2.trans ?_)
    have le : 2*P ≤ B^2 := (Nat.mul_le_mul bp pb).trans_eq (pow_two _).symm
    refine (Nat.pow_le_pow_left le 780).trans_eq ?_
    rw [←pow_mul]
    unfold B
    rw [←pow_mul,show P*(2*780)=1560*P by omega]
  have k : (2*P^300+1)*Fintype.card (WordSet P hp) ≤ 2^(303*P) := by
    have q : 1 ≤ P^300 := one_le_pow₀ (by omega)
    have p : 2*P^300+1 ≤ 2^(302*P) := by
      refine le_trans (by omega : 2*P^300+1 ≤ 3*P^300) ?_
      have a : 3 ≤ B^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left bp 2)
      refine (Nat.mul_le_mul a (Nat.pow_le_pow_left pb 300)).trans_eq ?_
      rw [←pow_add]
      unfold B
      rw [←pow_mul,show P*(2+300)=302*P by omega]
    exact (Nat.mul_le_mul p A).trans_eq (by rw [←pow_add,show 302*P+P=303*P by omega])
  have two : 1+Fintype.card (ProgramSet P hp) ≤ 2^(4*P) := by
    rw [show 4*P=3*P+P by omega,pow_add]
    exact (show 1+Fintype.card (ProgramSet P hp) ≤ 2^(3*P)*2 by
      have : 0 < 2^(3*P) := by positivity
      omega).trans (Nat.mul_le_mul_left _ bp)
  have nr : n*(1+Fintype.card (ProgramSet P hp)) ≤ 2^(1564*P) :=
    (Nat.mul_le_mul rows two).trans_eq (by rw [←pow_add,show 1560*P+4*P=1564*P by omega])
  have sm : 303*P ≤ 2^(10*P) := by
    have c : 303 ≤ 2^(9*P) := (by decide : 303 ≤ 2^9).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_le_mul c pb).trans_eq (by unfold B;rw [←pow_add,show 9*P+P=10*P by omega])
  refine (total_bound _ _ r).trans ((Nat.mul_le_mul I (Nat.pow_le_pow_left k _)).trans ?_)
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have m := (Nat.mul_le_mul sm nr).trans_eq (by rw [←pow_add,show 10*P+1564*P=1574*P by omega] :
      2^(10*P)*2^(1564*P)=2^(1574*P))
  have aux := sm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10*P ≤ 1574*P))
  refine le_trans (by omega : 3*P+303*P*(n*(1+Fintype.card (ProgramSet P hp))) ≤ 2^(1574*P)*2) ?_
  rw [←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms bits_bound
#print axioms actual_table
end FinalT2.Bill
