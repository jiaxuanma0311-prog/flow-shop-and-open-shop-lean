import T2.PathRounding

namespace FinalT2.Path.Rounding
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence Finset Real
noncomputable section
set_option exponentiation.threshold 100000

variable {P : ℕ} {C T : Type} [Fintype C] [LinearOrder T] [Fintype T] [Inhabited T]

def eps (P : ℕ) : ℝ := 1/(P:ℝ)^300
def R (P : ℕ) (hp : 2 ≤ P) := 2^(99750*(g P+1)) * segments P hp
def gamma (P : ℕ) (hp : 2 ≤ P) := 1/(R P hp:ℝ)
def controls (P : ℕ) (hp : 2 ≤ P) := 1+segments P hp*letters P*letters P

theorem base_bound (P : ℕ) (hp : 2 ≤ P) {r : ℕ} (hr : 0 < r) :
    B (eps P) (1/r) ≤ (301*(P.log2+1))*(2*r) := by
  have ep : 0 < eps P := by unfold eps; positivity
  have rp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have p : 0 < (P:ℝ) := by positivity
  have inv : 0 < (1:ℝ)/r := by positivity
  have upper : eps P ≤ 1 := by
    unfold eps; rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ P by omega))
  have log2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logP : log P ≤ (P.log2+1:ℕ) := by
    have le : (P:ℝ) ≤ (2:ℝ)^(P.log2+1) := by exact_mod_cast Nat.lt_log2_self.le
    refine (log_le_log p le).trans ?_
    rw [log_pow]
    exact mul_le_of_le_one_right (by positivity) log2
  have num : log (1+eps P) - log (eps P) ≤ (301:ℝ)*((P.log2+1:ℕ):ℝ) := by
    have le := (log_le_log (by positivity) (show 1+eps P ≤ 2 by linarith)).trans log2
    have eq : log (eps P) = -300*log P := by
      rw [eps,one_div,log_inv,log_pow]; norm_num
    rw [eq]
    push_cast at *
    linarith [Nat.cast_nonneg (α:=ℝ) P.log2]
  have den : 1 ≤ (2*r:ℝ)*log (1+1/(r:ℝ)) := by
    have v := log_le_sub_one_of_pos (inv_pos.mpr (show (0:ℝ)<1+1/r by positivity))
    rw [log_inv] at v
    have a := mul_le_mul_of_nonneg_right v (by positivity : (0:ℝ) ≤ 1+1/r)
    rw [sub_mul,inv_mul_cancel₀ (by positivity),one_mul] at a
    have b := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg r)
    have c : (1+1/(r:ℝ))*r = r+1 := by field_simp
    rw [mul_assoc,c,sub_mul,one_mul,c] at b
    nlinarith [mul_nonneg (sub_nonneg.mpr rp) (log_nonneg (show (1:ℝ) ≤ 1+1/r by linarith))]
  have h : (log (1+eps P)-log (eps P))/log (1+1/(r:ℝ)) ≤
      (((301*(P.log2+1))*(2*r):ℕ):ℝ) := by
    rw [div_le_iff₀ (log_pos (by linarith))]
    push_cast at *
    linarith [mul_le_mul_of_nonneg_left den (by positivity : (0:ℝ) ≤ 301*(P.log2+1))]
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)

theorem seg_pos (hp : 2 ≤ P) : 0 < segments P hp := by
  by_contra! h
  have e : root P 3 (by decide) hp = 0 := Nat.eq_zero_of_le_zero h
  have q := (root_spec P 3 (by decide) hp).1
  rw [e,zero_pow (by decide : denominator ≠ 0)] at q
  exact (not_lt_of_ge q) (pow_pos (by omega) _)

theorem Rpos (hp : 2 ≤ P) : 0 < R P hp := Nat.mul_pos (by positivity) (seg_pos hp)

theorem Dlower (hp : 2 ≤ P) : 2^(99800*g P) ≤ states P hp := by
  have x : 2^(g P * denominator) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self P.log2 denominator)).trans
      (Nat.log2_self_le (by omega))
  have a : (2^(99800*g P))^denominator ≤ (states P hp)^denominator := by
    refine le_trans ?_ (root_spec P 99800 (by decide) hp).1
    rw [←pow_mul,show 99800*g P*denominator = g P*denominator*99800 by ring,pow_mul]
    exact Nat.pow_le_pow_left x _
  exact le_of_not_gt fun w => not_lt_of_ge a (Nat.pow_lt_pow_left w (by decide))

theorem fits (hp : 2 ≤ P) (big : 3000 ≤ g P) :
    controls P hp * (B (eps P) (gamma P hp)+B (eps P) (gamma P hp)+1) ≤ states P hp := by
  have large : Large P := (by unfold Large; omega)
  let j := g P
  have seg : segments P hp ≤ 2^(3*(j+1)) := root_bound hp _
  have a : controls P hp ≤ 2^(1+(3*(j+1)+j+j)) := by
    unfold controls letters
    have one : 1 ≤ segments P hp * 2^g P * 2^g P :=
      Nat.mul_pos (Nat.mul_pos (seg_pos hp) (by positivity)) (by positivity)
    rw [pow_add _ 1,pow_one]
    apply le_trans (show _ ≤ 2*(segments P hp*2^g P*2^g P) by omega)
    rw [pow_add _ _ j,pow_add _ _ j]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ seg))
  have b : B (eps P) (gamma P hp) ≤
      2^((9+j)+(1+(99750*(j+1)+3*(j+1)))) := by
    refine le_trans (base_bound P hp (Rpos hp)) ?_
    rw [pow_add _ (9+j),pow_add _ 9,pow_add _ 1,pow_one,pow_add _ (99750*(j+1))]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (word_length large))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ seg))
  have four {x i : ℕ} (h : x ≤ 2^i) : x+x+1 ≤ 2^(2+i) := by
    rw [pow_add]
    have pos : 0 < 2^i := by positivity
    omega
  refine (Nat.mul_le_mul a (four b)).trans ?_
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by unfold j; omega)).trans (Dlower hp)

theorem column_error (hp : 2 ≤ P) (big : 3000 ≤ g P) (size : Fintype.card C ≤ controls P hp)
    (s : Scan (Fin (letters P)) C T) (c : C) (x : T) :
    let eps' := eps P
    let w := segments P hp
    let a := (1+gamma P hp)^(w+1)
    let p := fresh (exactProgram s) w (c,x)
    let q := mean (fun i => onRow (exactProgram s) (extend (constructed P hp i)) w (c,x))
    q+eps' ≤ a*(p+eps') + eps' ∧ 1-p+eps' ≤ a*(1-q+eps'+eps') := by
  intro e w a p q
  have ep : 0 < e := by unfold e eps; positivity
  have gp : 0 < gamma P hp := one_div_pos.mpr (by exact_mod_cast Rpos hp)
  let g₀ := gamma P hp
  let z := (c,code s e g₀ w c x)
  let m := rounded s e g₀
  have card : Fintype.card (C × Fin (B e g₀+B e g₀+1)) ≤ states P hp := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ size).trans (fits hp big)
  have k := one_sampling_table hp (by unfold Large; omega) _ card m z
  have upper : q ≤ fresh m w z + e := by
    have b := (abs_le.mp k).2
    exact (mean_mono fun i => row_mono s e g₀ (extend (constructed P hp i)) w c le_rfl).trans
      (sub_le_iff_le_add'.mp b)
  have rb : fresh m w z+e ≤ a*(p+e) ∧ 1-p+e ≤ a*(1-fresh m w z+e) :=
    round_bound s ep gp w c x
  constructor
  · linarith [rb.1]
  · exact rb.2.trans (mul_le_mul_of_nonneg_left (by linarith)
      (by unfold a; positivity))

#print axioms column_error
end
end FinalT2.Path.Rounding

