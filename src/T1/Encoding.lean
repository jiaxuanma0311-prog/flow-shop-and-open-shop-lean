import T1.Round
import T1.Li
namespace FinalT1.Shop
variable (s : Shop)

/-- The pair consists of unsigned integers. It encodes the divided entry
without any need to reduce a fraction. -/
def digits (v : Bool) (i : s.Op) (j : ℕ) : ℕ × ℕ :=
  (3^(j-s.e v i) * (s.p i.val*s.m),
   5^(j-s.e v i) * (s.B*2^s.e v i) * 2)

theorem digits_exact (v : Bool) (i : s.Op) (j : ℕ) :
    (3/5:ℝ)^(j-s.e v i) * s.c v i / 2 =
    ((s.digits v i j).1:ℝ) / ((s.digits v i j).2:ℝ) := by
  unfold c digits
  push_cast
  rw [div_pow, div_mul_div_comm, div_div]


theorem small (v : Bool) (i : s.Op) (j : ℕ) (hj : j < s.q) :
    Small (8*s.q + 2*Nat.log 2 s.B + 8) ((3/5:ℝ)^(j-s.e v i) * s.c v i / 2) := by
  let l := Nat.log 2 s.B
  let d := j-s.e v i
  have hd : d ≤ s.q := (Nat.sub_le _ _).trans hj.le
  have eq : s.e v i ≤ s.q := (s.e_le v i).trans (Nat.le_add_left _ _)
  have hm : s.m ≤ 2^s.q :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hb : s.B ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have base (a : ℕ) (ha : a ≤ 8) : a^d ≤ 2^(3*s.q) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (show a ≤ 2^3 from ha) d).trans
      (Nat.pow_le_pow_right (by decide) hd)
  refine ⟨(s.digits v i j).1,(s.digits v i j).2,?_,?_,?_,s.digits_exact v i j⟩
  · have := s.B_pos i
    simp only [digits]
    positivity
  · apply lt_of_le_of_lt (Nat.mul_le_mul (base 3 (by decide))
      (Nat.mul_le_mul ((s.p_le i).trans hb) hm))
    rw [←pow_add,←pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    unfold l
    omega
  · apply lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (base 5 (by decide))
      (Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) eq))))
    rw [←pow_add,←pow_add,←pow_succ]
    apply Nat.pow_lt_pow_right (by decide)
    unfold l
    omega
end FinalT1.Shop

