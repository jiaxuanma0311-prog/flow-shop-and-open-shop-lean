import Std

namespace SharpFlow.Advice.Eliminate.CheckWork

/-- The same exponent must work at every index, including composite P. -/
def Small (f : Nat → Nat) := ∃ e : Nat, ∀ i : Nat, f i ≤ (i+2)^e
namespace Small
variable {f g : Nat → Nat}

theorem const (n : Nat) : Small (fun _ => n) :=
  ⟨n,fun i => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)⟩
theorem par : Small (fun i => i+2) := ⟨1,fun _ => by simp⟩

theorem mono (hg : Small g) (h : ∀ i, f i ≤ g i) : Small f := by
  obtain ⟨e,he⟩ := hg
  exact ⟨e,fun i => Nat.le_trans (h i) (he i)⟩

theorem add (hf : Small f) (hg : Small g) : Small fun i => f i + g i := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun i => ?_⟩
  have x := Nat.le_trans (ha i) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have y := Nat.le_trans (hb i) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [Nat.pow_succ]
  exact Nat.le_trans (show f i + g i ≤ (i+2)^(a+b)*2 by omega) (Nat.mul_le_mul_left _ (by omega))

theorem mul (hf : Small f) (hg : Small g) : Small fun i => f i * g i := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun i => by rw [Nat.pow_add]; exact Nat.mul_le_mul (ha i) (hb i)⟩

theorem pow (hf : Small f) (n : Nat) : Small fun i => f i ^ n := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*n,fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (ha i) _⟩

end Small

/-- Syntax for loop bounds. Powers here have fixed exponent. The separate
cover instruction shifts one by log2(x)+1, also for zero. -/
inductive Dim where
  | lit (n : Nat)
  | param
  | add (a b : Dim)
  | mul (a b : Dim)
  | pred (a : Dim)
  | cover (a : Dim)
  | power (a : Dim) (k : Nat)

namespace Dim
def val (i : Nat) : Dim → Nat
  | .lit n => n
  | .param => i+2
  | .add a b => val i a + val i b
  | .mul a b => val i a * val i b
  | .pred a => val i a - 1
  | .cover a => 2^((val i a).log2 + 1)
  | .power a k => val i a ^ k

theorem small (d : Dim) : Small fun i => val i d := by
  induction d with
  | lit n => exact Small.const n
  | param => exact Small.par
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pred _ a => exact a.mono fun i => Nat.sub_le _ _
  | cover d h =>
    apply ((h.add (Small.const 1)).mul (Small.const 2)).mono
    intro i
    rw [val,Nat.pow_succ]
    apply Nat.mul_le_mul_right
    by_cases z : val i d = 0
    · rw [z,Nat.log2_zero]; decide
    exact Nat.le_trans (Nat.log2_self_le z) (Nat.le_succ _)
  | power _ k a => exact a.pow k

/-- Padded elementary word costs. Include literal loading, operand and
result lengths, shifts by repeated doubling, and k successive products.
The charge of cover also covers a scan for the highest bit. -/
def work (i : Nat) : Dim → Nat
  | .lit n => n+1
  | .param => i+3
  | .add a b => work i a + work i b + val i a + val i b + 2
  | .mul a b => work i a + work i b + val i a * val i b + 2
  | .pred a => work i a + 2
  | .cover a => work i a + 4*(val i a+1) + 2
  | .power a k => work i a + k + val i a ^ k + 2

theorem work_small (d : Dim) : Small fun i => work i d := by
  induction d with
  | lit n => exact Small.const _
  | param => exact Small.par.add (Small.const 1)
  | add a b h j => exact (((h.add j).add a.small).add b.small).add (Small.const 2)
  | mul a b h j => exact ((h.add j).add (a.small.mul b.small)).add (Small.const 2)
  | pred _ h => exact h.add (Small.const 2)
  | cover a h => exact (h.add ((Small.const 4).mul (a.small.add (Small.const 1)))).add (Small.const 2)
  | power a k h => exact ((h.add (Small.const k)).add (a.small.pow k)).add (Small.const 2)

theorem val_le (d : Dim) (i : Nat) : val i d ≤ work i d := by
  induction d with
  | lit n => exact Nat.le_succ _
  | param => exact Nat.le_succ _
  | add a b _ _ => rw [val,work]; omega
  | mul a b _ _ => rw [val,work]; omega
  | pred a h => rw [val,work]; omega
  | power a k _ => rw [val,work]; omega
  | cover a _ =>
    rw [val,work,Nat.pow_succ]
    by_cases z : val i a = 0
    · rw [z]; simp
    have := Nat.log2_self_le z
    omega
end Dim
end SharpFlow.Advice.Eliminate.CheckWork

