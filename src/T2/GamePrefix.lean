import T2.GameInterpolation
namespace FinalT2.GamePaper.Table
open FlowShop.Game.Projection.Bundle.Apply.Raw.Indexed
set_option maxHeartbeats 500000

variable {n q : ℕ}

def prefixValue (w : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*prefixValue w j + if h : j < n then (w ⟨j,h⟩).toNat else 0

theorem pref_succ (w : Fin n → Bool) (j : Fin n) :
    prefixValue w j.succ.val = 2*prefixValue w j.val + (w j).toNat := by
  rw [Fin.val_succ,prefixValue,dif_pos j.isLt]

theorem pref_head (w : Fin n → Bool) (b : Bool) (k : ℕ) (hk : k ≤ n) :
    prefixValue (prepend b w) (k+1) = 2^k*b.toNat + prefixValue w k := by
  induction k with
  | zero => simp [prefixValue,prepend]
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    change prefixValue (prepend b w) j.succ.succ.val = _ + prefixValue w j.succ.val
    rw [pref_succ,pref_succ w,show j.succ.val = k+1 from rfl,ih (by omega),pow_succ]
    have e : prepend b w j.succ = w j := by simp [prepend]
    rw [e]
    change 2*(2^k*b.toNat + prefixValue w k) + (w j).toNat =
      2^k*2*b.toNat + (2*prefixValue w k + (w j).toNat)
    ring

theorem pref_word (n m : ℕ) (h : m < 2^n) : prefixValue (word n m) n = m := by
  induction n generalizing m with
  | zero => simp only [pow_zero] at h;exact (show 0 = m by omega)
  | succ n ih =>
    rw [pow_succ] at h
    rw [word]
    split
    · next lt => rw [pref_head _ _ n le_rfl,ih _ lt]; simp
    · next ge =>
      rw [pref_head _ _ n le_rfl,ih _ (show m-2^n < 2^n by omega)]
      simp;omega

def carry (q x b : ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 => (2 * digit q x i + carry q x b i) / q

theorem carry_le (hq : 1 < q) (x : ℕ) {b : ℕ} (hb : b ≤ 1) (i : ℕ) :
    carry q x b i ≤ 1 := by
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [carry]
    have h := digit_lt (show 0 < q by omega) x i
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega))

theorem carry_step (q x b i : ℕ) :
    carry q x b (i+1) = carry q (x/q) ((2*(x%q)+b)/q) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [carry,digit,ih];rfl

theorem digit_update (hq : 0 < q) (x b i : ℕ) :
    digit q (2*x+b) i = (2 * digit q x i + carry q x b i) % q := by
  have e (x b : ℕ) : 2*x+b = 2*(x%q)+b+q*(2*(x/q)) := by
    have h := congrArg (2 * ·) (Nat.mod_add_div x q)
    calc
      _ = 2*(x%q+q*(x/q))+b := by exact congrArg (· + b) h.symm
      _ = _ := by ring
  induction i generalizing x b with
  | zero => rw [digit,e,Nat.add_mul_mod_self_left];rfl
  | succ i ih =>
    rw [digit,e,Nat.add_mul_div_left _ _ hq,add_comm _ (2*(x/q)),carry_step,digit]
    exact ih _ _

#print axioms pref_word
#print axioms digit_update
end FinalT2.GamePaper.Table
