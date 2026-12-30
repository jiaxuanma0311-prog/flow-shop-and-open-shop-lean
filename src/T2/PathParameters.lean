import T2.PathPrograms
namespace FinalT2.Path
set_option exponentiation.threshold 100000
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence Finset Real

def g (P : ℕ) := P.log2 / denominator
def letters (P : ℕ) := 2 ^ g P
def segments (P : ℕ) (hp : 2 ≤ P) := root P 3 (by decide) hp
def states (P : ℕ) (hp : 2 ≤ P) := root P 99800 (by decide) hp
def walk (P : ℕ) := 60*((P-1).log2 + 1)
def countRows (P : ℕ) := 2^(13*walk P)
def Large (P : ℕ) := 1000 ≤ g P

instance (P : ℕ) : NeZero (letters P) := ⟨by unfold letters; positivity⟩

theorem log_bound (n : ℕ) (hn : 24 ≤ n) : (n+1)*denominator ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    unfold denominator at *
    omega

variable {P : ℕ}

theorem word_length (h : Large P) : P.log2+1 ≤ letters P := by
  apply le_trans _ (log_bound (g P) (le_trans (by decide : 24 ≤ 1000) h))
  unfold g denominator
  omega

theorem root_bound (hp : 2 ≤ P) {a : ℕ} (ha : a ≤ denominator) :
    root P a ha hp ≤ 2^(a*(g P + 1)) := by
  apply (root_spec P a ha hp).2
  have b : P < 2^((g P+1)*denominator) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold g denominator; omega))
  apply (Nat.pow_le_pow_left b.le _).trans
  rw [←pow_mul,←pow_mul,show (g P+1)*denominator*a = a*(g P+1)*denominator by ring]

theorem root_le (hp : 2 ≤ P) {a : ℕ} (ha : a ≤ denominator) :
    root P a ha hp ≤ P :=
  (root_spec P a ha hp).2 _ (Nat.pow_le_pow_right (by omega) ha)

theorem size_key (hp : 2 ≤ P) (h : Large P) :
    (P.log2+1) * (letters P * states P hp * segments P hp) ≤ P := by
  have estimate : g P + (g P + 99800*(g P+1) + 3*(g P+1)) ≤ P.log2 := by
    unfold Large g denominator at *
    omega
  refine le_trans (Nat.mul_le_mul (word_length h) (Nat.mul_le_mul
    (Nat.mul_le_mul (le_refl (letters P)) (root_bound hp (a:=99800) (by decide)))
    (root_bound hp (a:=3) (by decide)))) ?_
  unfold letters
  rw [←pow_add,←pow_add,←pow_add]
  exact (Nat.pow_le_pow_right (by decide) estimate).trans (Nat.log2_self_le (by omega))

abbrev ProgramSet (P : ℕ) (hp : 2 ≤ P) := Description (Fin (letters P)) (segments P hp) (states P hp)
abbrev WordSet (P : ℕ) (hp : 2 ≤ P) := Fin (segments P hp) → Fin (letters P)

theorem tests_size (q w u : ℕ) :
    Fintype.card (Description (Fin q) w u) = u*(2^u*u^(q*u*w)) := by
  simp only [Description,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,pow_mul]

theorem programs_bound (hp : 2 ≤ P) (h : Large P) :
    Fintype.card (ProgramSet P hp) ≤ 2^(3*P) := by
  unfold ProgramSet
  rw [tests_size]
  have le : states P hp ≤ P := root_le hp _
  have a : states P hp ≤ 2^(P.log2+1) := le.trans Nat.lt_log2_self.le
  have b : states P hp ^ (letters P * states P hp * segments P hp) ≤ 2^P := by
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (size_key hp h)
  rw [show 3*P = P+(P+P) by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (le.trans Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) b)

theorem words_bound (hp : 2 ≤ P) (h : Large P) :
    Fintype.card (WordSet P hp) ≤ 2^P := by
  have pos : 1 ≤ states P hp := by
    by_contra! e
    have z : root P 99800 (by decide) hp = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)
    have q := (root_spec P 99800 (by decide) hp).1
    rw [z,zero_pow (by decide : denominator ≠ 0)] at q
    exact (not_lt_of_ge q) (pow_pos (by omega) _)
  have b : g P ≤ letters P := Nat.lt_two_pow_self.le
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,letters,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (size_key hp h)
  have p : g P ≤ letters P * states P hp := b.trans (Nat.le_mul_of_pos_right _ pos)
  exact (Nat.mul_le_mul_right _ p).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem number_rows (hp : 2 ≤ P) :
    P^780 ≤ countRows P ∧ countRows P ≤ (2*P)^780 := by
  have u := Nat.lt_log2_self (n:=P-1)
  have v := Nat.log2_self_le (n:=P-1) (by omega)
  have le : P ≤ 2^((P-1).log2+1) := by omega
  have ge : 2^((P-1).log2+1) ≤ 2*P := by rw [pow_succ]; omega
  unfold countRows walk
  rw [show 13*(60*((P-1).log2+1)) = ((P-1).log2+1)*780 by omega,pow_mul]
  exact ⟨Nat.pow_le_pow_left le _, Nat.pow_le_pow_left ge _⟩

theorem concentration (hp : 2 ≤ P) (h : Large P) :
    (Fintype.card (ProgramSet P hp) : ℝ) ≤ exp (countRows P * (1/((P^300:ℕ):ℝ))^2/4) := by
  have le : (Fintype.card (ProgramSet P hp) : ℝ) ≤ (2:ℝ)^(3*P) := by
    exact_mod_cast programs_bound hp h
  have ex : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (le.trans (pow_le_pow_left₀ (by norm_num) ex _)).trans ?_
  rw [←exp_nat_mul,exp_le_exp,mul_one,Nat.cast_pow,div_pow,one_pow,←pow_mul,
    ←mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  have v : 12 ≤ P^179 := (by decide : 12 ≤ 2^4).trans
    ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have u : (3*P*4)*P^(300*2) ≤ countRows P := calc
    _ = 12*P*P^(300*2) := by rw [show 3*P*4 = 12*P by omega]
    _ ≤ P^179*P*P^(300*2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v)
    _ = P^780 := by rw [←pow_succ,←pow_add]
    _ ≤ _ := (number_rows hp).1
  exact_mod_cast u

def constructed (P : ℕ) (hp : 2 ≤ P) : Fin (countRows P) → WordSet P hp :=
  table (letters P) (segments P hp) (states P hp) (P^300) (countRows P)

theorem one_sampling_table (hp : 2 ≤ P) (h : Large P) :
    ∀ (S : Type) [Fintype S], Fintype.card S ≤ states P hp →
      ∀ (q : Program (Fin (letters P)) S) x,
      |mean (fun i => onRow q (extend (constructed P hp i)) (segments P hp) x)
       - fresh q (segments P hp) x| ≤ 1/(P:ℝ)^300 := by
  intro S _ size q x
  have u : 0 < P^300 := pow_pos (by omega) _
  have v : 0 < countRows P := by unfold countRows; positivity
  letI : Nonempty (Fin (countRows P)) := ⟨⟨0,v⟩⟩
  have gt := good_table u v (concentration hp h)
  rw [← Nat.cast_pow]
  exact both gt size q x

#print axioms one_sampling_table
end FinalT2.Path

